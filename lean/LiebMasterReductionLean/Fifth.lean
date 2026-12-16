module

public import LiebMasterReductionLean.Prices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

theorem fifth_nonneg (C : Square a) : 0 ≤ fifth C :=
  Real.rpow_nonneg (add_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) _

theorem fifth_pow (C : Square a) : fifth C ^ 5 =
    ‖(C.permanent + C.det) / 2‖ ^ 5 + ‖(C.permanent - C.det) / 2‖ ^ 5 := by
  unfold fifth
  rw [one_div, show (5 : ℝ) = ↑(5 : ℕ) by norm_num]
  exact Real.rpow_inv_natCast_pow (by positivity) (by decide)

theorem two_point_square (z w : ℂ) :
    ‖(z + w) / 2‖ ^ 2 + ‖(z - w) / 2‖ ^ 2 = (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [norm_div, norm_div, Complex.norm_two, div_pow, div_pow,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub,
    Complex.sq_norm, Complex.sq_norm]
  ring

theorem fifth_le_maxPD (C : Square a) : fifth C ≤ maxPD C := by
  let x := ‖(C.permanent + C.det) / 2‖
  let y := ‖(C.permanent - C.det) / 2‖
  let t := maxPD C
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hp : ‖C.permanent‖ ≤ t := le_max_left _ _
  have hd : ‖C.det‖ ≤ t := le_max_right _ _
  have ht := (norm_nonneg _).trans hp
  have hs : x ^ 2 + y ^ 2 ≤ t ^ 2 := by
    rw [show x ^ 2 + y ^ 2 = _ from two_point_square C.permanent C.det]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hd 2]
  have hxt : x ≤ t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht (by linarith [sq_nonneg y])
  have hyt : y ≤ t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ht (by linarith [sq_nonneg x])
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) ht
  rw [fifth_pow]
  calc
    x ^ 5 + y ^ 5 = x ^ 2 * x ^ 3 + y ^ 2 * y ^ 3 := by ring
    _ ≤ x ^ 2 * t ^ 3 + y ^ 2 * t ^ 3 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxt _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyt _) (sq_nonneg _))
    _ = (x ^ 2 + y ^ 2) * t ^ 3 := (add_mul _ _ _).symm
    _ ≤ t ^ 2 * t ^ 3 := mul_le_mul_of_nonneg_right hs (pow_nonneg ht _)
    _ = t ^ 5 := by ring

theorem fifth_lower (A : Pack 5 b) (d : Fin b → ℝ) (hd : ∀ i, fifthDiag A i ≤ d i) :
    (prices A fifth).permanent ≤ (movingMax A d).permanent := by
  refine perm_mono (fun i j => fifth_nonneg (block A i j)) ?_
  intro i j
  change fifth (block A i j) ≤ if i = j then d i else maxPD (block A i j)
  split
  · subst j
    exact hd i
  · exact fifth_le_maxPD _

/-- First inequality of (1.3), without a Gram hypothesis. -/
theorem fifth_first (A : Pack 5 b) :
    (prices A fifth).permanent ≤ (movingMax A (fifthDiag A)).permanent :=
  fifth_lower _ _ fun _ => le_rfl

theorem movingMax_mono (A : Pack 5 b) {d e : Fin b → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hle : ∀ i, d i ≤ e i) :
    (movingMax A d).permanent ≤ (movingMax A e).permanent := by
  apply perm_mono
  · intro i j
    change 0 ≤ if i = j then d i else maxPD (block A i j)
    split
    · exact hd i
    · exact (norm_nonneg _).trans (le_max_left _ _)
  · intro i j
    change (if i = j then d i else maxPD (block A i j)) ≤
      if i = j then e i else maxPD (block A i j)
    split
    · exact hle i
    · exact le_rfl

/-- Homogeneous form of the fifth-power identity in the diagonal estimate. -/
theorem fifth_real_pow (C : Square a) (p d : ℝ) (hP : C.permanent = p) (hD : C.det = d)
    (hd : 0 ≤ d) (hdp : d ≤ p) :
    fifth C ^ 5 = (p ^ 5 + 10 * p ^ 3 * d ^ 2 + 5 * p * d ^ 4) / 16 := by
  rw [fifth_pow, hP, hD, norm_div, norm_div, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (by linarith : 0 ≤ p + d),
    Complex.norm_of_nonneg (sub_nonneg.mpr hdp), Complex.norm_two]
  ring

end Lieb
