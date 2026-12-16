module

public import LiebMasterReductionLean.CyclicPath
public import Mathlib.GroupTheory.Nilpotent

/-!
# Regular actions on systems of blocks

For a normal subgroup containing a point stabilizer the quotient acts
regularly on the blocks of that orbit. Use its full support in the motion
estimate, retaining an arbitrary action on the other orbits.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem Minimal.orbit_blocks (h : Minimal H) (i : I) {a b : ℕ}
    (ha : 1 ≤ a) (u : orbit H i ≃ Fin b × Fin a) (p : H →* Perm (Fin b))
    (hp : ∀ (g : H) (j : orbit H i), (u (orbitAction H i g j)).1 = p g (u j).1)
    (hn : ∃ g, p g ≠ 1) :
    1 < ∑ g ∈ Motion.rest p.range,
      (Motion.budget a ((g.val.supportFinset.card + 1) / 3))⁻¹ := by
  let s := orbit H i
  let q := action H sᶜ (fun g k => not_congr (orbit_invariant H i g k))
  let e := (Equiv.sumCongr u.symm (Equiv.refl ↥sᶜ)).trans (Equiv.Set.sumCompl s)
  refine h.motion_obstruction ha e p ?_ hn
  intro g
  obtain ⟨τ,hτ⟩ := shear (u.permCongr (orbitAction H i g)) (p g) (fun j k => by
    rw [Equiv.permCongr_apply,hp,u.apply_symm_apply])
  refine ⟨τ,q g,Perm.ext ?_⟩
  intro x
  rw [Equiv.permCongr_apply,Equiv.symm_symm]
  apply e.symm_apply_eq.mpr
  cases x with
  | inl z =>
    rw [← hτ]
    change g.val (u.symm z).val = (u.symm (u (orbitAction H i g (u.symm z)))).val
    rw [u.symm_apply_apply]
    rfl
  | inr z => rfl

private theorem regular_budget {a b : ℕ} (ha : 1 ≤ a) (hb : 1 < b)
    (hs : b ≤ (1+a)^((b+1)/3)) (T : Subgroup (Perm (Fin b)))
    (hc : Nat.card T ≤ b) (hf : ∀ g : T, g ≠ 1 → ∀ i, g.val i ≠ i) :
    ∑ g ∈ Motion.rest T, (Motion.budget a ((g.val.supportFinset.card + 1) / 3))⁻¹ ≤ 1 := by
  let k := (b+1)/3
  have he (g : T) (hg : g ∈ Motion.rest T) : g.val.supportFinset.card = b := by
    have ht : g.val.supportFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i => Perm.mem_supportFinset_iff.mpr
        (hf g (Finset.mem_erase.mp hg).1 i)
    rw [ht,Finset.card_univ,Fintype.card_fin]
  calc
    _ = ∑ _g ∈ Motion.rest T, (Motion.budget a k)⁻¹ :=
      Finset.sum_congr rfl fun g hg => by rw [he g hg]
    _ ≤ 1 := by
      rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one
        (Motion.budget_pos ha (show 1 ≤ k by omega))]
      rw [Motion.rest,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Motion.budget,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
      rw [Nat.card_eq_fintype_card] at hc
      exact sub_le_sub (by exact_mod_cast hc.trans hs) le_rfl

theorem Minimal.normal_budget (h : Minimal H) (i : I) (N : Subgroup H) [N.Normal]
    (hs : stabilizer H i ≤ N) (hn : N ≠ ⊤) :
    (1 + (stabilizer H i).relIndex N)^((N.index+1)/3) < N.index := by
  let S := stabilizer H i
  let a := Fintype.card (N ⧸ S.subgroupOf N)
  let b := Fintype.card (H ⧸ N)
  have ha : 1 ≤ a := Fintype.card_pos
  have hb : 1 < b := by
    simpa only [Subgroup.index_eq_card,Nat.card_eq_fintype_card] using N.one_lt_index_of_ne_top hn
  let x := Fintype.equivFin (H ⧸ N)
  let y := Fintype.equivFin (N ⧸ S.subgroupOf N)
  let v := orbitEquivQuotientStabilizer H i
  let u := (v.trans (Subgroup.quotientEquivProdOfLE hs)).trans (Equiv.prodCongr x y)
  let π := QuotientGroup.mk' N
  let r := x.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (H ⧸ N) (H ⧸ N))
  let p := r.comp π
  have hu (g : H) : (u (v.symm (QuotientGroup.mk g))).1 = x (π g) := by
    simp only [u,Equiv.trans_apply,v.apply_symm_apply]
    rfl
  have hp (g : H) (j : orbit H i) : (u (orbitAction H i g j)).1 = p g (u j).1 := by
    obtain ⟨z,rfl⟩ := v.symm.surjective j
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective z
    have he : orbitAction H i g (v.symm (QuotientGroup.mk k)) =
        v.symm (QuotientGroup.mk (g*k)) := rfl
    rw [he,hu,hu,map_mul]
    change _ = x (π g * x.symm (x (π k)))
    rw [x.symm_apply_apply]
  have hf (g : H) (j : Fin b) (he : p g j = j) : π g = 1 := by
    change x (π g * x.symm j) = j at he
    exact mul_right_cancel ((x.eq_symm_apply.mpr he).trans (one_mul _).symm)
  have ht : ∃ g, p g ≠ 1 := by
    have : Nontrivial (H ⧸ N) := Fintype.one_lt_card_iff_nontrivial.mp hb
    obtain ⟨z,hz⟩ := exists_ne (1 : H ⧸ N)
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N z
    exact ⟨g,fun hg => hz (hf g (x 1) (by rw [hg]; rfl))⟩
  have hf' (g : p.range) (hg : g ≠ 1) (j : Fin b) : g.val j ≠ j := by
    obtain ⟨_,g,rfl⟩ := g
    intro he
    apply hg
    apply Subtype.ext
    change r (π g) = 1
    rw [hf g j he,map_one]
  have hc : Nat.card p.range ≤ b := by
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective (fun g : p.range => g.val (x 1)) ?_).trans_eq
      (Fintype.card_fin _)
    intro g k he
    by_contra hne
    apply hf' (k⁻¹*g) (fun he => hne (inv_mul_eq_one.mp he).symm) (x 1)
    change k.val⁻¹ (g.val (x 1)) = _
    change g.val (x 1) = k.val (x 1) at he
    rw [he]; simp
  rw [Subgroup.relIndex,Subgroup.index_eq_card,Subgroup.index_eq_card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  by_contra! he
  exact (h.orbit_blocks i ha u p hp ht).not_ge (regular_budget ha hb he p.range hc hf')

end Lieb.Reduction
