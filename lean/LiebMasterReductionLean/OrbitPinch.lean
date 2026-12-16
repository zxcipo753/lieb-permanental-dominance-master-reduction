module

public import LiebMasterReductionLean.OrbitSupport

/-!
# Removing all entries between distinct orbits

Pinching along an invariant set preserves every subgroup monomial.
The two-block permanent inequality says the permanent can only decrease.
-/

@[expose] public section
noncomputable section
open Matrix Equiv MulAction
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
  {H : Subgroup (Perm I)}

def pinch (s : Set I) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => if i ∈ s ↔ j ∈ s then A i j else 0

theorem pinch_bound (hp : A.PosSemidef) (s : Set I) :
    (pinch s A).PosSemidef ∧ (pinch s A).permanent ≤ A.permanent := by
  let e := Equiv.Set.sumCompl s
  let B := A.submatrix e e
  have he : (pinch s A).submatrix e e =
      Direct (B.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inr Sum.inr) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [e,B,pinch,Direct,i.property,j.property]
      | inr j => simp [e,B,pinch,Direct,i.property,show j.val ∉ s from j.property]
    | inr i =>
      cases j with
      | inl j => simp [e,B,pinch,Direct,show i.val ∉ s from i.property,j.property]
      | inr j => simp [e,B,pinch,Direct,show i.val ∉ s from i.property,show j.val ∉ s from j.property]
  have hb : B.PosSemidef := hp.submatrix e
  constructor
  · have ht := direct_psd (hb.submatrix Sum.inl) (hb.submatrix Sum.inr)
    rw [← he] at ht
    simpa [Matrix.submatrix_submatrix] using ht.submatrix e.symm
  rw [← perm_reindex (pinch s A) e,he,direct_permanent (hb.submatrix _) (hb.submatrix _)]
  exact (cut_sum hb).trans_eq (perm_reindex A e)

def OrbitDiagonal (H : Subgroup (Perm I)) (A : Matrix I I ℂ) : Prop :=
  ∀ i j, j ∉ orbit H i → A i j = 0

theorem orbit_pinching (H : Subgroup (Perm I)) (hp : A.PosSemidef) :
    ∃ B : Matrix I I ℂ, B.PosSemidef ∧ B.permanent ≤ A.permanent ∧
      (∀ g : H, term B g.val = term A g.val) ∧ OrbitDiagonal H B := by
  suffices ∀ s : Finset I, ∃ B : Matrix I I ℂ, B.PosSemidef ∧ B.permanent ≤ A.permanent ∧
      (∀ g : H, term B g.val = term A g.val) ∧
      (∀ i ∈ s, ∀ j, j ∉ orbit H i → B i j = 0) by
    simpa [OrbitDiagonal] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨A,hp,le_rfl,fun _ => rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,hb,hp',ht,hs⟩ := ih
    obtain ⟨hc,hle⟩ := pinch_bound hb (orbit H i)
    refine ⟨_,hc,hle.trans hp',?_,?_⟩
    · intro g
      rw [← ht g]
      exact Finset.prod_congr rfl fun j _ => ite_eq_left (orbit_invariant H i g j).symm
    intro j hj k hk
    rw [pinch,of_apply]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ite_eq_right (fun he => hk (he.mp (mem_orbit_self _)))
    simp [hs j hj k hk]

end Lieb.Reduction
