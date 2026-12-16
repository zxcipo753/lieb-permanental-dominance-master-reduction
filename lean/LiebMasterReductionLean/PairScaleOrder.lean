module

public import LiebMasterReductionLean.PairCurve

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairScale
open Real
variable {s t : ℝ}

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_mul_natCast hx,show (1/3 : ℝ)*(↑(3:ℕ))=1 by norm_num,rpow_one]

theorem phi_nn (hs : 0 ≤ s) : 0 ≤ phi s := by unfold phi; positivity

theorem phi_pos (hs : 0 < s) : 0 < phi s := by unfold phi; positivity

theorem phi_le (hs : 0 ≤ s) : phi s ≤ s := by
  unfold phi
  refine (div_le_self (by positivity) (one_le_rpow (by nlinarith [sq_nonneg (min s 1)])
    (by norm_num))).trans (mul_le_of_le_one_right hs (min_le_right _ _))

theorem frac_mono (hs : 0 ≤ s) (he : s ≤ t) :
    s / (1+2*s^2)^(1/3 : ℝ) ≤ t / (1+2*t^2)^(1/3 : ℝ) := by
  have ht := hs.trans he
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [div_pow,div_pow,root_cube (by positivity),root_cube (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ hs he 3,
    mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (s*t))]

theorem phi_lt (hs : 0 ≤ s) (he : s < t) : phi s < phi t := by
  have ht := hs.trans_lt he
  rw [phi,phi,mul_div_assoc,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left
    (frac_mono (le_min hs zero_le_one) (min_le_min he.le le_rfl)) hs).trans_lt
    (mul_lt_mul_of_pos_right he (by positivity))

theorem phi_mono (hs : 0 ≤ s) (he : s ≤ t) : phi s ≤ phi t := by
  rcases he.eq_or_lt with rfl|h
  · exact le_rfl
  exact (phi_lt hs h).le

def product (s : ℝ) := k s * phi s

theorem product_lt (hs : 0 ≤ s) (he : s < t) : product s < product t :=
  (mul_le_mul_of_nonneg_right (k_mono hs he.le) (phi_nn hs)).trans_lt
    (mul_lt_mul_of_pos_left (phi_lt hs he) (k_pos (hs.trans_lt he)))

theorem product_reflect (ht : 0 ≤ t) (h : product s ≤ product t) : s ≤ t :=
  le_of_not_gt fun e => (product_lt ht e).not_ge h

end PairScale
end Lieb
