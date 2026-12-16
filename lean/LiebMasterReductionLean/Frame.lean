module

public import LiebMasterReductionLean.RowBound

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

variable {b : ℕ}

theorem off_frame (C : Square 5) :
    edgeLoad C ^ 5 ≤ ∏ k, rowEnergy C k := by
  rw [edgeLoad_pow, rowConstant, maxPD]
  split
  next h =>
    rw [max_eq_left h, div_le_iff₀ (by norm_num)]
    have he := permanent_rows C
    norm_num [Nat.factorial] at he
    linarith only [he]
  next h =>
    rw [max_eq_right (le_of_not_ge h),div_one]
    exact determinant_rows C

theorem unit_energy {a : ℕ} {A : Pack a b} (hu : ∀ r, A r r = 1)
    (i : Fin b) (k : Fin a) : 1 ≤ rowEnergy (block A i i) k := by
  have he := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖block A i i k j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hx : block A i i k k = 1 := hu _
  rw [hx, norm_one, one_pow] at he
  exact he

theorem internal_frame {A : Pack 5 b} (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (i : Fin b) : (1 + internalLoad A i) ^ 5 ≤ ∏ k, rowEnergy (block A i i) k := by
  unfold internalLoad
  rcases max_choice 0 (73/100 * packetP A i ^ (2/5 : ℝ) - 1) with h|h
  · rw [h, add_zero, one_pow]
    have he := Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ => zero_le_one)
      (fun k _ => unit_energy hu i k)
    simpa using he
  rw [h, add_sub_cancel, mul_pow, ← Real.rpow_mul_natCast (packetP_nonneg hA i),
    show (2/5:ℝ) * ↑(5:ℕ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
  have he := permanent_rows (block A i i)
  rw [norm_eq_re (permanent_nonneg (block_psd hA i))] at he
  norm_num [Nat.factorial] at he
  unfold packetP
  linarith only [he,sq_nonneg (block A i i).permanent.re]

def frame (A : Pack 5 b) (i j : Fin b) :=
  if i = j then 1 + internalLoad A i else edgeLoad (block A i j)

theorem frame_nonneg (A : Pack 5 b) (i j : Fin b) : 0 ≤ frame A i j := by
  unfold frame
  split
  · exact add_nonneg zero_le_one (le_max_left _ _)
  · exact edgeLoad_nonneg _

theorem frame_bound {A : Pack 5 b} (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (i j : Fin b) : frame A i j ^ 5 ≤ ∏ k, rowEnergy (block A i j) k := by
  unfold frame
  split
  next h => subst j; exact internal_frame hA hu _
  exact off_frame _

theorem frame_update (A : Pack 5 b) (x : Fin b → ℝ) (i : Fin b) :
    ∑ j, frame A i j * Balance.coefficient (x j) =
      Balance.update (internalLoad A) (loadMatrix A) x i := by
  have he (j : Fin b) : frame A i j =
      (if i = j then 1 + internalLoad A i else 0) + loadMatrix A i j := by
    unfold frame loadMatrix
    rw [of_apply]
    split <;> simp
  simp_rw [he,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  rw [Fintype.sum_ite_eq]
  rfl

end Five
end Lieb
