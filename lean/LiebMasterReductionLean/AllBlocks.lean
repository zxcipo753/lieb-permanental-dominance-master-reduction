module

public import LiebMasterReductionLean.FivePartner
public import LiebMasterReductionLean.Lifts

/-! Apply the top permutation estimates to every block, regardless of
whether the block carries any transpositions. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def BlockRestrictions (H : Subgroup (Perm I)) : Prop :=
  ∀ (i : I) (B : Set (orbit H i)), IsBlock (orbitAction H i).range B → ¬ IsTrivialBlock B →
    let a := B.ncard
    let b := (orbit (orbitAction H i).range B).ncard
    5 ≤ b ∧ ∃ (u : orbit H i ≃ Fin b × Fin a) (p : H →* Perm (Fin b)),
      (∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1) ∧
      (∀ j k : Fin b, ∃ g : H, p g j = k) ∧
      1 < ∑ g ∈ Motion.rest p.range, (Motion.budget a ((g.val.supportFinset.card + 1) / 3))⁻¹

theorem Minimal.all_blocks (h : Minimal H) : BlockRestrictions H := by
  intro i B hB hnt
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  obtain ⟨ha,hb,_⟩ := block_bounds hB hnt
  let a := B.ncard
  let b := (orbit (orbitAction H i).range B).ncard
  have : NeZero a := ⟨by unfold a; omega⟩
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  have hn : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  obtain ⟨u,hu⟩ := block_label hB hn rfl rfl
  let q : H →* wreath a b :=
    (u.permCongrHom.toMonoidHom.comp (orbitAction H i)).codRestrict (wreath a b)
      (fun g => hu ((orbitAction H i).rangeRestrict g))
  let p := topAction.comp q
  have hx (z : wreath a b) (x : Fin b × Fin a) : (z.val x).1 = topAction z x.1 := by
    obtain ⟨⟨σ,τ⟩,rfl⟩ := wreathEquiv.surjective z
    rw [topAction_apply]
    rfl
  have he (g : H) (j : orbit H i) : (u (orbitAction H i g j)).1 = p g (u j).1 := by
    have hh := hx (q g) (u j)
    change (u.permCongr (orbitAction H i g) (u j)).1 = p g (u j).1 at hh
    simpa only [Equiv.permCongr_apply,u.symm_apply_apply] using hh
  have ht := blocks_transitive he
  obtain ⟨j,k,hjk⟩ := exists_pair_ne (Fin b)
  obtain ⟨g,hg⟩ := ht j k
  have hne : ∃ g, p g ≠ 1 := ⟨g,fun h => hjk (by rw [← hg,h]; rfl)⟩
  refine ⟨?_,u,p,he,ht,h.orbit_blocks i (show 1 ≤ a by unfold a; omega) u p he hne⟩
  have := h.profile.packets i B hB hnt
  by_contra! hl
  apply h.no_short_orbit he hb
  right
  exact ⟨by omega,by omega⟩

theorem Minimal.small_orbit_blocks (h : Minimal H) (i : I) (hc : Fintype.card (orbit H i) < 14)
    (ht : ¬ IsPreprimitive (orbitAction H i).range (orbit H i)) :
    ∃ B : Set (orbit H i), IsBlock (orbitAction H i).range B ∧ B.ncard = 2 ∧
      ((orbit (orbitAction H i).range B).ncard = 5 ∨ (orbit (orbitAction H i).range B).ncard = 6) := by
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  by_contra hn
  apply ht
  constructor
  intro B hB
  by_contra hnt
  have hb := (h.all_blocks i B hB hnt).1
  obtain ⟨ha,_,hm⟩ := block_bounds hB hnt
  have := Nat.mul_le_mul_left B.ncard hb
  have := Nat.mul_le_mul_right (orbit (orbitAction H i).range B).ncard ha
  exact hn ⟨B,hB,by omega,by omega⟩

theorem Minimal.transitive_cutoff [Nonempty I] (h : Minimal H)
    (ht : ∀ i j : I, ∃ g : H, g.val i = j) (hn : Fintype.card I < 14)
    (hp : ¬ IsPreprimitive H I) : Fintype.card I = 10 ∨ Fintype.card I = 12 := by
  let i := Classical.arbitrary I
  let e : I →ₑ[(orbitAction H i).rangeRestrict] (orbit H i) :=
    { toFun := fun j => ⟨j,mem_orbit_iff.mpr (ht i j)⟩
      map_smul' := fun _ _ => rfl }
  have he : Function.Bijective e :=
    ⟨fun _ _ h => congrArg Subtype.val h, fun j => ⟨j.val,rfl⟩⟩
  have hc := Fintype.card_congr (Equiv.ofBijective e he)
  have hnp := mt (isPreprimitive_congr (orbitAction H i).rangeRestrict_surjective he).mpr hp
  obtain ⟨B,hB,h₂,hb⟩ := h.small_orbit_blocks i (hc ▸ hn) hnp
  let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  have hne : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  have hm := hB.ncard_block_mul_ncard_orbit_eq hne
  rw [h₂,Nat.card_eq_fintype_card] at hm
  omega

end Lieb.Reduction
