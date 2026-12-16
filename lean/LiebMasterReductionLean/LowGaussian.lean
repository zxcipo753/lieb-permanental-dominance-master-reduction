module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

public import LiebMasterReductionLean.QuadraticLaplace
public import LiebMasterReductionLean.AffineReplacement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
def band (x t : ℝ) := 2*x * exp (-(x^2)*t^2)
def diff (x t : ℝ) := (1-exp (-(x*t^2)))/t^2

theorem band_mean {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi 0, band x t) = √π := by
  rw [band_def,integral_const_mul,integral_gaussian_Ioi,sqrt_div pi_pos.le,sqrt_sq hx.le]
  field_simp
  where
    band_def : band x = fun t => 2*x * exp (-(x^2)*t^2) := rfl

theorem band_int {x : ℝ} (hx : 0 < x) :
    IntegrableOn (band x) (Ioi 0) :=
  ((integrable_exp_neg_mul_sq (pow_pos hx 2)).const_mul (2*x)).integrableOn

theorem band_horizontal {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    (∫ u in Ioc 0 (√x), band u t) = diff x t := by
  have hd (u : ℝ) :
      HasDerivAt (fun y : ℝ => -exp (-(y^2)*t^2)/t^2) (band u t) u := by
    have hu := (((((hasDerivAt_id' u).pow 2).neg.mul_const (t^2)).exp).neg.div_const (t^2))
    convert hu using 1
    simp only [band,Nat.cast_ofNat,Pi.neg_apply,Pi.pow_apply]
    field_simp
    ring
  have hi : Continuous (fun y => band y t) := by unfold band; fun_prop
  rw [← intervalIntegral.integral_of_le (sqrt_nonneg x),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hi.intervalIntegrable _ _)]
  simp only [diff,sq_sqrt hx,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul,exp_zero,neg_mul]
  ring

end Low
end Lieb
