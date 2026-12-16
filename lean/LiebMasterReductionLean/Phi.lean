module

public import LiebMasterReductionLean.DerivativePolynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels

open Real MeasureTheory

/-- The integrand in the derivative representation of Φ. The even
extension is used only to differentiate the integral at the origin. -/
def integrand (x : ℝ) := (|x| / (1+|x|))^2 * density |x|

def phi (x : ℝ) := x - log (1+x) - ∫ t in (0:ℝ)..x, integrand t

theorem integrand_continuous : Continuous integrand := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases he : x = 0
  · subst x
    have ht : Continuous (fun t : ℝ => (|t|/(1+|t|))^2) := by
      exact ((continuous_id.abs.div (continuous_const.add continuous_id.abs)
        (fun t => by change 1+|t| ≠ (0:ℝ); positivity))).pow _
    have h := ht.continuousAt (x := 0)
    rw [ContinuousAt] at h ⊢
    have hz : integrand 0 = 0 := by simp [integrand]
    rw [hz]
    simp only [abs_zero, zero_div, zero_pow (by decide : 2 ≠ 0)] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · exact fun t => mul_nonneg (sq_nonneg _) (exp_pos _).le
    · intro t
      exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (by unfold beta; positivity)))
  have hp : 0 < |x| := abs_pos.mpr he
  have hu := continuousAt_id (x := x) |>.abs
  have hh := continuousAt_const (y := (1:ℝ)) |>.add hu
  exact ((hu.div hh (by change 1+|x| ≠ (0:ℝ); positivity)).pow 2).mul
    (((continuousAt_const (y := (1:ℝ))).div (hu.mul hh) (by change |x| * (1+|x|) ≠ (0:ℝ); positivity)).neg.rexp)

theorem phi_zero : phi 0 = 0 := by simp [phi]

def phiSlope (x : ℝ) := x - x^2/(1+x)*density x

theorem phi_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt phi (phiSlope x / (1+x)) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (integrand_continuous.intervalIntegrable 0 x (μ := volume))
    (integrand_continuous.stronglyMeasurableAtFilter _ _) integrand_continuous.continuousAt
  have hd := ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log
    (by change 1+x ≠ 0; positivity))).sub h
  convert hd using 1
  · rfl
  · rw [integrand,abs_of_nonneg hx,phiSlope]
    field_simp
    ring

theorem exp_square (z : ℝ) (hz : 0 ≤ z) : z^2 * exp (-z) ≤ 5/9 := by
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2:ℝ)) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have he : z/2 ≤ exp (z/2 - 1) := by linarith only [Real.add_one_le_exp (z/2-1)]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [← Real.exp_natCast_mul] at hh
  have hd := mul_le_mul hh (by linarith only [ht] : (36:ℝ)/5 ≤ exp 2)
    (by norm_num) (Real.exp_pos _).le
  rw [← exp_add, show (↑(2:ℕ) : ℝ)*(z/2-1)+2=z by norm_num; ring] at hd
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hd]

theorem small_derivative {x : ℝ} (hx : 0 < x) :
    (x/(1+x))^2 * density x ≤ 5/4*x^4 := by
  have h := exp_square (beta x) (by unfold beta; positivity)
  have he : (x/(1+x))^2 * density x = x^4 * (beta x ^ 2 * exp (-beta x)) := by
    unfold density beta
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx.le 4), pow_nonneg hx.le 4]

end Panels
end Lieb
