module

public import LiebMasterReductionLean.LightDelete
public import LiebMasterReductionLean.DoubleCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow
open Real Route Discount
variable {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}

variable {T : Matrix (Fin (b+2)) (Fin (b+2)) ℝ}

theorem largest (hd : ∀ i, T i i = 0) :
    ∃ (i : Fin (b+2)) (j : Fin (b+1)), Cap T (√(T i (i.succAbove j))) := by
  let f (p : Fin (b+2) × Fin (b+1)) := √(T p.1 (p.1.succAbove p.2))
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,j,fun r s => ?_⟩
  by_cases he : s = r
  · subst s; rw [hd,sqrt_zero]; exact sqrt_nonneg _
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
  exact h (r,k) (Finset.mem_univ _)

theorem normalized_face {V : Matrix (Fin (b+1)) (Fin (b+1)) ℝ} (z : Fin (b+1)) :
    face (1+V) z = 1+face V z := by
  ext i j
  simp [face,Matrix.add_apply,Matrix.one_apply,Fin.succAbove_right_injective.eq_iff]

theorem drop_two {A : Pack 4 (b+2)} (ht : Data A T) (hl : Light (edges T))
    (i : Fin (b+2)) (j : Fin (b+1)) {x : ℝ} (hx : 0 ≤ x) (hc : Cap (edges T) x) :
    T.permanent ≤ (T i i * T (i.succAbove j) (i.succAbove j) * (1+charge x)^2) *
      (face (face T i) j).permanent := by
  have hh := two_cost (edges_nn ht.nn) (edges_diag T) hl hc hx i j
  rw [Discount.scaled_perm ht,Discount.scaled_perm (face_data (face_data ht i) j),
    face_edges,face_edges]
  refine (mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg fun _ _ => ht.nn _ _)).trans_eq ?_
  rw [Fin.prod_univ_succAbove _ i,Fin.prod_univ_succAbove _ j]
  simp only [face_apply]
  ring

theorem table_face (A : Pack 4 (b+1)) (i : Fin (b+1)) :
    face (table A) i = table (deletePacket A i) := by
  ext r s
  simp only [face_apply,table,replaceDiag,of_apply,Fin.succAbove_right_injective.eq_iff]
  rfl

end SparseRow
end Lieb
