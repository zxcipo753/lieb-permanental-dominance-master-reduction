module

public import LiebMasterReductionLean.AxisCauchy

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

namespace Spectrum
variable (a c : Spectrum d)

variable {s t : ℝ}

theorem to_edge {w z u δ r : ℝ} (hw : 0 ≤ w) (hwz : w ≤ z) (hd : 0 ≤ δ)
    (he : z^2 ≤ u*(z+δ)) (hu : 0 ≤ u) (hr : 0 ≤ r) (hc : r*(w+δ) ≤ 1) :
    r*w^2 ≤ u := by
  by_cases hz : z+δ ≤ 0
  · have h : w = 0 := by linarith
    simp [h,hu]
  apply le_of_mul_le_mul_right _ (lt_of_not_ge hz)
  have ht : r*w ≤ 1 := by linarith only [hc,mul_nonneg hr hd]
  linarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg w),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hw (sub_nonneg.mpr hwz)),
    mul_nonneg (sub_nonneg.mpr hwz) (hw.trans hwz)]

theorem one_small (hs : 0 ≤ s) (ht : s ≤ 0.1) {w : ℝ}
    (hw : 0 ≤ w) (hc : w ≤ 0.102) (he : w ≤ a.dot c a.f c.f) :
    8.5 * w^2 ≤ a.dot c (a.G s) c.f := by
  rcases le_or_gt w 0.06 with h|h
  · exact to_edge hw he (by norm_num) (a.left_control c hs ht)
      (a.dot_nn c (a.G_nn s) c.nn) (by norm_num) (by linarith)
  have hh := a.dot_loss c (by positivity) (a.G_loss hs ht) c.nn c.cap
  linarith only [he,hh,ht,h,hc,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hc)]

theorem two_small (hs : 0 ≤ s) (ht : s ≤ 0.1) (ht' : 0 ≤ t) (hu : t ≤ 0.1)
    {w : ℝ} (hw : 0 ≤ w) (hc : w ≤ 0.102) (he : w ≤ a.dot c a.f c.f) :
    4.8 * w^2 ≤ a.dot c (a.G s) (c.G t) :=
  to_edge hw he (by norm_num) (a.both_control c hs ht ht' hu)
    (a.dot_nn c (a.G_nn s) (c.G_nn t)) (by norm_num) (by linarith)

end Spectrum
end PairAxes
end Lieb
