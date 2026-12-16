module

public import LiebMasterReductionLean.LowGaussian

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
def rational (t : ℝ) := (t^4+12*t^2+48)/(t^2+4)^3
def primary (t : ℝ) := 15/16*arctan (t/2)+7/8*(t/(t^2+4))+t/(t^2+4)^2

theorem rational_eq {t : ℝ} (ht : 0 < t) :
    rational t = (1-((1+t^2/4)^3)⁻¹)/t^2 := by
  unfold rational
  field_simp
  ring

theorem primary_deriv (t : ℝ) : HasDerivAt primary (rational t) t := by
  have hi := hasDerivAt_id' t
  have hd := (hi.pow 2).add_const 4
  have hp : t^2+4 ≠ 0 := by positivity
  have ha := ((hasDerivAt_arctan (t/2)).comp t (hi.div_const 2)).const_mul (15/16)
  have hb := (hi.div hd hp).const_mul (7/8)
  have hc := hi.div (hd.pow 2) (pow_ne_zero 2 hp)
  convert (ha.add hb).add hc using 1
  · rfl
  simp only [rational,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

theorem limit_frac : Tendsto (fun t : ℝ => t/(t^2+4)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
  · filter_upwards [eventually_gt_atTop 0] with t ht using by positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  linarith

theorem limit_primary : Tendsto primary atTop (𝓝 (15*π/32)) := by
  have ha : Tendsto (fun t : ℝ => arctan (t/2)) atTop (𝓝 (π/2)) :=
    tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have hb : Tendsto (fun t : ℝ => t/(t^2+4)^2) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t^2+4) atTop atTop :=
      tendsto_atTop_mono (f:=fun t : ℝ => t^2) (fun t => by linarith)
        (tendsto_pow_atTop (by decide : 2 ≠ 0))
    convert limit_frac.div_atTop ht using 1
    funext t
    rw [pow_two (t^2+4),div_mul_eq_div_div]
  convert ((ha.const_mul (15/16)).add (limit_frac.const_mul (7/8))).add hb using 2
  · rfl
  ring

theorem integral_rational :
    (∫ t in Ioi 0, rational t) = 15*π/32 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => primary_deriv t)
    (by intro t _; unfold rational; positivity) limit_primary]
  simp [primary]

end Low
end Lieb
