module

public import LiebMasterReductionLean.MasterCases

/-! A finite-degree consequence of the orbit and packet restrictions. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction

/-- Below fourteen letters only primitive comparisons and two families
of subgroups preserving pairs need to be tested. -/
theorem upper_below_fourteen_iff (hb : SignedBlocks) :
    UpperBelow 14 ↔
      (∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n → n < 14 →
        IsPreprimitive H (Fin n) → (n = 6 → ¬ Group.IsSolvable H) → Upper H) ∧
      (∀ (b : ℕ) (H : Subgroup (Perm (Fin b × Fin 2))), b = 5 ∨ b = 6 →
        H ≤ wreath 2 b → IsPretransitive H (Fin b × Fin 2) → Upper H) := by
  constructor
  · intro h
    constructor
    · intro n _ H _ hn _ _
      exact h _ (by simpa using hn) H
    intro b H hb' _ _
    have : NeZero b := ⟨by omega⟩
    exact h _ (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; omega) H
  rintro ⟨hp,hw⟩ I _ _ _ hc G
  change Upper G
  by_contra hf
  have hd : ¬ Dominance := fun h => hf (fun V _ _ _ ρ hi A ha => (h I G V ρ hi A ha).2)
  obtain ⟨J,_,_,_,N,hm⟩ := minimal_failure hd
  have hn : Fintype.card J < 14 := by
    by_contra! hh
    exact hf (hm.degree _ (hc.trans_le hh) G)
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  obtain ⟨ht,_⟩ := (hH.cases_fin hb).resolve_right (fun h => hn.not_ge h.size)
  have : IsPretransitive H (Fin (Fintype.card J)) := ⟨ht⟩
  by_cases hpr : IsPreprimitive H (Fin (Fintype.card J))
  · exact hH.failure (hp _ _ hH.degree_ge_six hn hpr
      (fun h hs => hH.failure (upper_six_solvable ((Fintype.card_fin _).trans h) hs)))
  let i : Fin (Fintype.card J) := 0
  let e : orbit H i ≃ Fin (Fintype.card J) :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,
      fun j => ⟨⟨j,mem_orbit_iff.mpr (ht i j)⟩,rfl⟩⟩
  let v : Fin (Fintype.card J) →ₑ[(orbitAction H i).rangeRestrict] (orbit H i) :=
    { toFun := e.symm
      map_smul' := by
        intro g x
        apply e.injective
        change e (e.symm (g.val x)) = g.val (e (e.symm x))
        simp }
  have hnp := mt (isPreprimitive_congr (f := v) (orbitAction H i).rangeRestrict_surjective
    e.symm.bijective).mpr hpr
  have hsmall : Fintype.card (orbit H i) < 14 := by
    rwa [Fintype.card_congr e,Fintype.card_fin]
  obtain ⟨B,hB,h₂,hb'⟩ := hH.small_orbit_blocks i hsmall hnp
  let b := (orbit (orbitAction H i).range B).ncard
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  obtain ⟨u,hu⟩ := block_label hB ((Set.ncard_pos (Set.toFinite B)).mp (by omega)) h₂ rfl
  let t : Fin b × Fin 2 ≃ Fin (Fintype.card J) := u.symm.trans e
  obtain ⟨K,hK,r,hr⟩ := hH.on_letters t
  apply hK.failure
  apply hw b K hb'
  · intro g hg
    obtain ⟨z,hz⟩ := r.surjective ⟨g,hg⟩
    have hq := hu ((orbitAction H i).rangeRestrict z)
    have he : g = u.permCongr (orbitAction H i z) := by
      rw [← show (r z).val = g from congrArg Subtype.val hz,hr]
      apply Perm.ext
      intro x
      apply t.injective
      rw [Equiv.permCongr_apply,t.apply_symm_apply,Equiv.symm_symm,Equiv.permCongr_apply]
      change z.val (t x) = e (u.symm (u _))
      rw [u.symm_apply_apply]
      rfl
    exact he.symm ▸ hq
  constructor
  intro x y
  obtain ⟨z,hz⟩ := ht (t x) (t y)
  refine ⟨r z,?_⟩
  change (r z).val x = y
  rw [hr,Equiv.permCongr_apply,Equiv.symm_symm,hz,t.symm_apply_apply]

end Lieb.Reduction
