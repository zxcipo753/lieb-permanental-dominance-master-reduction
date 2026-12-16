module

public import LiebMasterReductionLean.SupportedBlocks
public import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Classes of letters joined by transpositions

The translates of a class form a system of blocks. Every permutation
preserving each class separately belongs to the subgroup.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [DecidableEq I] {H : Subgroup (Perm I)}

theorem move_swap (g : H) (i j : I) (h : swap i j ∈ H) : swap (g.val i) (g.val j) ∈ H := by
  rw [← symm_trans_swap_trans i j g.val]
  exact H.mul_mem g.property (H.mul_mem h (H.inv_mem g.property))

def swapStab (H : Subgroup (Perm I)) (i : I) : Subgroup H where
  carrier := {g | swap (g.val i) i ∈ H}
  one_mem' := by change swap i i ∈ H; rw [swap_self]; exact H.one_mem
  mul_mem' {g h} hg hh := SubmonoidClass.swap_mem_trans H (move_swap g _ _ hh) hg
  inv_mem' {g} hg := by
    have hh := move_swap g⁻¹ (g.val i) i hg
    rw [Subgroup.coe_inv,show ∀ z, g.val⁻¹ (g.val z) = z from g.val.symm_apply_apply,swap_comm] at hh
    exact hh

variable [Fintype I]

theorem supported_swaps (g : Perm I) (h : ∀ i, swap (g i) i ∈ H) : g ∈ H := by
  let S := {t : Perm I | t ∈ H ∧ t.IsSwap}
  have hh : Subgroup.closure S ≤ H := (Subgroup.closure_le _).mpr fun _ ht => ht.1
  apply hh
  rw [mem_closure_isSwap (S := S) (fun _ ht => ht.2)]
  refine ⟨Set.toFinite _,fun i => ?_⟩
  by_cases he : g i = i
  · rw [he]; exact mem_orbit_self i
  rw [← swap_mem_closure_isSwap (S := S) (fun _ ht => ht.2)]
  exact Subgroup.subset_closure ⟨h i,g i,i,he,rfl⟩

theorem swap_coordinates (H : Subgroup (Perm I)) (i : I) :
    ∃ (a b : ℕ) (u : orbit H i ≃ Fin b × Fin a) (p : H →* Perm (Fin b)),
      1 ≤ a ∧ 1 ≤ b ∧
      (∀ g j, (u (orbitAction H i g j)).1 = p g (u j).1) ∧
      (∀ j k : orbit H i, (u j).1 = (u k).1 ↔ swap j.val k.val ∈ H) := by
  let S := stabilizer H i
  let N := swapStab H i
  have hs : S ≤ N := by
    intro g hg
    change swap (g.val i) i ∈ H
    rw [show g.val i = i from MulAction.mem_stabilizer_iff.mp hg,swap_self]
    exact H.one_mem
  let a := Fintype.card (N ⧸ S.subgroupOf N)
  let b := Fintype.card (H ⧸ N)
  let x := Fintype.equivFin (H ⧸ N)
  let y := Fintype.equivFin (N ⧸ S.subgroupOf N)
  let v := orbitEquivQuotientStabilizer H i
  let u := (v.trans (Subgroup.quotientEquivProdOfLE hs)).trans (Equiv.prodCongr x y)
  let p := x.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (H ⧸ N))
  have hu (g : H) : (u (v.symm (QuotientGroup.mk g))).1 = x (QuotientGroup.mk g) := by
    simp only [u,Equiv.trans_apply,v.apply_symm_apply]
    rfl
  refine ⟨a,b,u,p,Fintype.card_pos,Fintype.card_pos,?_,?_⟩
  · intro g j
    obtain ⟨z,rfl⟩ := v.symm.surjective j
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective z
    have he : orbitAction H i g (v.symm (QuotientGroup.mk k)) =
        v.symm (QuotientGroup.mk (g*k)) := rfl
    rw [he,hu,hu]
    change _ = x (g • x.symm (x (QuotientGroup.mk k)))
    rw [x.symm_apply_apply]
    rfl
  · intro j k
    obtain ⟨z,rfl⟩ := v.symm.surjective j
    obtain ⟨w,rfl⟩ := v.symm.surjective k
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective w
    rw [hu,hu,x.injective.eq_iff,QuotientGroup.eq]
    change swap (g.val⁻¹ (r.val i)) i ∈ H ↔ swap (g.val i) (r.val i) ∈ H
    constructor
    · intro h
      have hh := move_swap g _ _ h
      rwa [show ∀ z, g.val (g.val⁻¹ z) = z from g.val.apply_symm_apply,swap_comm] at hh
    · intro h
      have hh := move_swap g⁻¹ _ _ h
      rwa [Subgroup.coe_inv,show ∀ z, g.val⁻¹ (g.val z) = z from g.val.symm_apply_apply,swap_comm] at hh

end Lieb.Reduction
