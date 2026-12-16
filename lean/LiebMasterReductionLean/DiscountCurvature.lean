module

public import LiebMasterReductionLean.IncomingConstants

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
/-! A supporting-line proof of the edge inequality (d17). The reciprocal
cube root is handled by a quadratic remainder. No differentiation at the
join of the two formulas for the discount is needed. -/

def D (d w : ℝ) := 1+2*w^2+2*max (w-2*d) 0 ^ 2
def slopeD (d w : ℝ) := 4*w+4*max (w-2*d) 0
def T (d w : ℝ) := D d w ^ (1/3:ℝ)
def price (d w : ℝ) := w^2/T d w

variable {d w v t z u : ℝ}

theorem D_ge (d w : ℝ) : 1+2*w^2 ≤ D d w := le_add_of_nonneg_right (by positivity)

theorem T_cube (d w : ℝ) : T d w ^ 3 = D d w := by
  rw [T,root_cube (by unfold D; positivity)]

theorem T_one (d w : ℝ) : 1 ≤ T d w :=
  one_le_rpow (le_trans (le_add_of_nonneg_right (by positivity)) (D_ge d w)) (by norm_num)

theorem T_pos (d w : ℝ) : 0 < T d w := zero_lt_one.trans_le (T_one _ _)

theorem T_max (hd : 0 ≤ d) (hw : 0 ≤ w) (hh : w ≤ 0.93) : T d w ≤ 1.65 := by
  have he : max (w-2*d) 0 ≤ w := max_le (by linarith) hw
  apply (pow_le_pow_iff_left₀ (T_pos d w).le (by norm_num) (by decide : 3 ≠ (0:ℕ))).mp
  rw [T_cube,D]
  nlinarith [pow_le_pow_left₀ (le_max_right _ _) he 2]

theorem hinge (x y : ℝ) :
    max y 0 ^ 2 ≤ max x 0 ^ 2 + 2*max x 0*(y-x) + (y-x)^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
    rcases le_total 0 y with h|h
    · rw [max_eq_left h]; linarith
    rw [max_eq_right h]; nlinarith
  rw [max_eq_right h]
  rcases le_total 0 y with h'|h'
  · rw [max_eq_left h']; nlinarith
  rw [max_eq_right h']; nlinarith

theorem D_increment (d w v : ℝ) :
    D d v - D d w ≤ slopeD d w*(v-w)+4*(v-w)^2 := by
  unfold D slopeD
  linarith only [hinge (w-2*d) (v-2*d)]

theorem fourth (hw : 0 ≤ w) (hh : w ≤ 0.93) (ht : 1 ≤ t) (he : 1+2*w^2 ≤ t^3) :
    4.4*w^2 ≤ t^4 := by
  have h : 0 ≤ (t-1.39)^2*(3*t^2+2*1.39*t+1.39^2) := by
    have : 0 ≤ t := by linarith
    positivity
  linarith only [h,he,pow_le_pow_left₀ hw hh 2]

theorem remainder_cap (ht : 1 ≤ t) (hu : t ≤ 1.65)
    (hz : 0 < z) (hh : z ≤ 1.65) :
    z+3*t^2/(z+2*t) ≤ 3.3 := by
  rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 1.65+z),
    mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 3*t+2*z-1.65)]

theorem cauchy {A B : ℝ} (hz : 0 < z) (ht : 0 < t) (he : z+t ≤ 3.3) :
    10/33*(A+B)^2 ≤ A^2/z+B^2/t := by
  have h : (A+B)^2 ≤ (z+t)*(A^2/z+B^2/t) := by
    field_simp
    nlinarith [sq_nonneg (A*t-B*z)]
  linarith only [h,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ A^2/z+B^2/t)]

end WeakAxis
end Lieb
