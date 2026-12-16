module

public import LiebMasterReductionLean.PairEnergy

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

variable {b d : ℕ} {A : Pack 2 b}

theorem weight_reciprocal (X : Lists d 2 b) (i j : Fin b) :
    weight (block (Xᴴ * X) i j) ≤ reciprocal X i j :=
  price_reciprocal X i j weight (fun _ hp => cross hp 0 1)

theorem matching_edge (hp : A.PosSemidef) {i j : Fin b} (h : i ≠ j) :
    packetP A i * packetP A j + 2 * weight (block A i j)^2 ≤ packetValue A {i,j} := by
  obtain ⟨Y,hY⟩ := gram_factor hp
  let e := (Fintype.equivFin (Fin b × Fin 2)).symm
  let X : Lists _ 2 b := Y.submatrix e id
  have hx : Xᴴ * X = A := by
    rw [← hY]
    ext i j
    simp only [X,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    exact Equiv.sum_comp e (fun k => star (Y k i) * Y k j)
  rw [← hx]
  have he := reciprocal_gain (n:=1) X h (weight_nonneg _) (weight_reciprocal X i j)
  norm_num at he
  exact he

def mass (A : Pack 2 b) (i j : Fin b) :=
  packetP A i * packetP A j + 2 * weight (block A i j)^2

theorem matching (hp : A.PosSemidef) (i j k l : Fin b) (hi : i ≠ j) (hk : k ≠ l)
    (hd : Disjoint ({i,j} : Finset (Fin b)) {k,l})
    (hu : ({i,j} : Finset (Fin b)) ∪ {k,l} = Finset.univ) :
    mass A i j * mass A k l ≤ A.permanent.re := by
  have he := value_union hp hd
  rw [hu,value_univ] at he
  exact (mul_le_mul (matching_edge hp hi) (matching_edge hp hk)
    (add_nonneg (mul_nonneg (packetP_nonneg hp k) (packetP_nonneg hp l)) (by positivity))
    (value_nonneg hp _)).trans he

theorem matching_floor (hp : A.PosSemidef) (i j k l : Fin b) :
    packetP A i * packetP A j * (packetP A k * packetP A l) +
      8*(weight (block A i j) * weight (block A k l))^2 ≤ mass A i j * mass A k l := by
  unfold mass
  linarith only [mul_le_mul_of_nonneg_right (cross hp i j) (sq_nonneg (weight (block A k l))),
    mul_le_mul_of_nonneg_right (cross hp k l) (sq_nonneg (weight (block A i j)))]

end Pairs
end Lieb
