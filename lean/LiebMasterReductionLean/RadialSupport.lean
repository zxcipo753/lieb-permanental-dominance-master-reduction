module

public import LiebMasterReductionLean.RadialPrice

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
variable {s L w g t : ℝ}

def signal (L s : ℝ) := L+1.7*(1+s)

def floor (L s : ℝ) :=
  2*(log (signal L s) - 0.578 + correction (L/signal L s)) - log 2 -
    1.7*L*J (1.7*(1+s)/L)

def slope (w : ℝ) := w+0.468*w^2
def intercept (w : ℝ) := -(w^2/2+0.312*w^3)

theorem correction_lower {x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hu : x ≤ 0.32) :
    intercept w + slope w*x ≤ correction x := by
  have h : 0 ≤ 1/6-x^2/10-0.156 := by nlinarith
  unfold intercept slope correction
  linarith only [mul_nonneg h (pow_nonneg hx 3),sq_nonneg (x-w),
    mul_nonneg (sq_nonneg (x-w)) (add_nonneg hx (by positivity : 0 ≤ 2*w))]

theorem signal_pos (hl : 1 ≤ L) (hs : 0.86 ≤ s) : 0 < signal L s := by
  unfold signal; linarith

theorem correction_line (hl : 1 ≤ L) (hu : L ≤ 1.415) (hs : 0.86 ≤ s) (hw : 0 ≤ w) :
    intercept w * signal L s + slope w*L ≤ correction (L/signal L s)*signal L s := by
  have he := signal_pos hl hs
  have hx : 0 ≤ L/signal L s := div_nonneg (zero_le_one.trans hl) he.le
  have ht : L/signal L s ≤ 0.32 := by
    rw [div_le_iff₀ he]; unfold signal; linarith
  have h := mul_le_mul_of_nonneg_right (correction_lower hw hx ht) he.le
  rwa [add_mul,mul_assoc (slope w),div_mul_cancel₀ _ he.ne'] at h

theorem log_line {m : ℝ} (ht : 0 < t) (hg : 0 < g) (hm : m ≤ log g) :
    (m+1)*t - g ≤ log t * t := by
  have h := log_le_sub_one_of_pos (div_pos hg ht)
  rw [Real.log_div hg.ne' ht.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h ht.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hm ht.le]

/-- A lower support for the net gain, after multiplication by the
positive signal. In each coordinate its quadratic coefficient is nonpositive. -/
def margin (g w m b r c e L s : ℝ) :=
  (2*(m+1-0.578+intercept w)-0.69315 - 1.7*(b*L+r*1.7*(1+s)) - (c+e*s)) *
    signal L s + 2*slope w*L - 2*g

theorem margin_bound {m b r c e : ℝ} (hl : 1 ≤ L) (hu : L ≤ 1.415) (hs : 0.86 ≤ s)
    (hg : 0 < g) (hw : 0 ≤ w) (hm : m ≤ log g)
    (hj : ∀ x, 0 ≤ x → J x ≤ b+r*x) (hb : PairScale.B s ≤ c+e*s)
    (he : 0 ≤ margin g w m b r c e L s) : PairScale.B s ≤ floor L s := by
  have ht := signal_pos hl hs
  have h₁ := correction_line hl hu hs hw
  have h₂ := log_line ht hg hm
  have hp : 0 < L := by linarith
  have hq : 0 ≤ 1.7*(1+s)/L := by
    have : 0 < s := by linarith
    positivity
  have h₃ := mul_le_mul_of_nonneg_left (hj _ hq) hp.le
  rw [mul_add L b,mul_left_comm L r,mul_div_cancel₀ _ hp.ne'] at h₃
  unfold margin at he
  unfold floor
  apply le_of_mul_le_mul_right _ ht
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right h₃ ht.le,
    mul_le_mul_of_nonneg_right hb ht.le,mul_le_mul_of_nonneg_right two_log ht.le]

theorem between {a b x y u v : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y)
    (hl : 0 ≤ u+v*a-y*a^2) (hr : 0 ≤ u+v*b-y*b^2) : 0 ≤ u+v*x-y*x^2 := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rwa [le_antisymm (hb.trans_eq h.symm) ha]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  linarith only [mul_nonneg (sub_nonneg.mpr hb) hl,mul_nonneg (sub_nonneg.mpr ha) hr,
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)) hy)
      (sub_nonneg.mpr h.le)]

end Radial
end Lieb
