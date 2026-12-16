module

public import LiebMasterReductionLean.LevelAverage
public import LiebMasterReductionLean.DenseRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real Panels
def dSlope (w : ℝ) := w+w^2/2-w^4/2
def drift (w : ℝ) := w*dSlope w

theorem d_nn {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ dSlope w := by
  unfold dSlope
  linarith only [hw,pow_le_pow_of_le_one hw hu (by decide : 2 ≤ 4)]

theorem d_tangent {w t : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (ht : 0 ≤ t) (hv : t ≤ 1) :
    correction w+dSlope w*(t-w) ≤ correction t := by
  have hh : 0 ≤ 1/2+(t+2*w)/6-(t^3+2*t^2*w+3*t*w^2+4*w^3)/10 := by
    linarith only [hu,hv,pow_le_of_le_one hw hu (by decide : 3 ≠ 0),
      pow_le_of_le_one ht hv (by decide : 3 ≠ 0),
      mul_le_of_le_one_right ht (pow_le_one₀ hw hu (n:=2)),
      mul_le_of_le_one_left hw (pow_le_one₀ ht hv (n:=2))]
  unfold correction dSlope
  linarith only [mul_nonneg hh (sq_nonneg (t-w))]

theorem d_support {z y : ℝ} (hz : 1 ≤ z) (hy : 1 ≤ y) :
    correction (1/z) - drift (1/z)*(log y-log z) ≤ correction (1/y) := by
  have hp := zero_lt_one.trans_le hz
  have hq := zero_lt_one.trans_le hy
  have hw := div_nonneg zero_le_one hp.le
  have hu := (div_le_one hp).mpr hz
  have ht := d_tangent hw hu (div_nonneg zero_le_one hq.le) ((div_le_one hq).mpr hy)
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hl
  have hh : (1/z)*(z/y-1) = 1/y-1/z := by field_simp
  have he := (mul_le_mul_of_nonneg_left hl hw).trans_eq hh
  unfold drift
  linarith only [ht,mul_le_mul_of_nonneg_left he (d_nn hw hu)]

def gain (x k Y : ℝ) :=
  4 * (log (x*Y) + correction (1/Y) - 0.578 - k*x*J (Y-1))

def tilt (x k Y : ℝ) := 4*(1-drift (1/Y)-k*x*jSlope (Y-1))

theorem gain_support {z y x k : ℝ} (hx : 0 < x) (hk : 0 ≤ k) (hz : 1 < z) (hy : 1 < y) :
    gain x k z + tilt x k z*(log y-log z) ≤ gain x k y := by
  have hh := supportJ (sub_pos.mpr hz) (sub_pos.mpr hy)
  rw [remainderJ,remainderJ,add_sub_cancel,add_sub_cancel] at hh
  unfold gain tilt
  rw [Real.log_mul hx.ne' (by linarith),Real.log_mul hx.ne' (by linarith)]
  linarith only [d_support hz.le hy.le,mul_le_mul_of_nonneg_left hh (mul_nonneg hk hx.le)]

end Levels
end Lieb
