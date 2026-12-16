module

public import LiebMasterReductionLean.ClockBlend

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
open Panels
def base (x k z : ℝ) := 4*(log z + correction (1/z) - 0.578 - k*x*J (z-1))
def estimate (k z x u : ℝ) :=
  base x k z + 4*log x + tilt x k z*(log (u/x)-log z)

variable {x k z u v a b t δ : ℝ}

theorem estimate_eq (hx : 0 < x) (hz : 1 < z) (k u : ℝ) :
    estimate k z x u = gain x k z + tilt x k z*(log (u/x)-log z) := by
  rw [estimate,gain,base,Real.log_mul hx.ne' (by linarith)]; ring

theorem estimate_gain (hx : 0 < x) (hk : 0 ≤ k) (hz : 1 < z) (hu : 1 < u/x) :
    estimate k z x u ≤ gain x k (u/x) := by
  rw [estimate_eq hx hz]
  exact gain_support hx hk hz hu

theorem tilt_blend (a b t k z : ℝ) :
    tilt (blend t a b) k z = blend t (tilt a k z) (tilt b k z) := by unfold tilt blend; ring

theorem base_blend (a b t k z : ℝ) :
    base (blend t a b) k z = blend t (base a k z) (base b k z) := by unfold base blend; ring

theorem estimate_q (hx : 0 < x) (ht : UnitWeight t) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 ≤ tilt x k z) :
    blend t (estimate k z x u) (estimate k z x v) ≤ estimate k z x (blend t u v) := by
  have hh := log_blend ht (div_pos hu hx) (div_pos hv hx)
  rw [show blend t (u/x) (v/x) = blend t u v/x by unfold blend; ring] at hh
  unfold estimate
  unfold blend at *
  linarith only [mul_le_mul_of_nonneg_left hh hs]

theorem blend_pos (ht : UnitWeight t) (ha : 0 < a) (hb : 0 < b) : 0 < blend t a b := by
  unfold blend
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos h hb)

theorem error_term (ht : UnitWeight t) (hd : 0 ≤ δ) {e : ℝ} (he : e ≤ 4*δ) :
    t*(1-t)*e ≤ δ := by
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)),
    mul_nonneg hd (sq_nonneg (1-2*t))]

theorem estimate_x (ht : UnitWeight t) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 ≤ tilt (blend t a b) k z) (hh : tilt (blend t a b) k z ≤ 4)
    (hd : 0 ≤ δ) (he : (tilt a k z-tilt b k z)*(log (u/a)-log (v/b)) ≤ 4*δ) :
    blend t (estimate k z a u) (estimate k z b v) ≤
    estimate k z (blend t a b) (blend t u v) + δ := by
  have h₁ := mul_le_mul_of_nonneg_left (log_blend ht ha hb) (sub_nonneg.mpr hh)
  have h₂ := mul_le_mul_of_nonneg_left (log_blend ht hu hv) hs
  have h₃ := error_term ht hd he
  rw [Real.log_div hu.ne' ha.ne',Real.log_div hv.ne' hb.ne'] at h₃
  unfold estimate
  rw [Real.log_div hu.ne' ha.ne',Real.log_div hv.ne' hb.ne',
    Real.log_div (blend_pos ht hu hv).ne' (blend_pos ht ha hb).ne',base_blend]
  rw [tilt_blend] at h₁ h₂ ⊢
  unfold blend at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]

end Clock
end Lieb
