module

public import LiebMasterReductionLean.FixedRadial

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
namespace Shift
def lower (w : Shift) (s L y : ℝ) :=
  let l := chargeLine w.jt w.jz
  2*(val (logLo w.log.root)+1-val w.log.z*y⁻¹-0.578+approx (L*y⁻¹))-
    0.69315-k s*(L*val l.b+val l.m*(y-L))-w.price.upper s

def result (w : Shift) (b : Box) :=
  let l := chargeLine w.jt w.jz
  let q := (w.X b).reciprocal
  let ratio := b.total*q
  two*(pt (logLo w.log.root)+one-pt w.log.z*q-pt 578000000000+
     (half+pt 140000000000*ratio)*ratio.sq)-pt 693150000000-
     b.scale*(b.total*pt l.b+pt l.m*(w.X b-b.total))-w.price.form b

variable {b : Box} {p : Point} {s L c d r u v y : ℝ} {w : Shift}
variable (h : Located b p s L c d r u v)
include h

theorem result_ok (hx : 0 < (w.X b).lo) :
    (w.result b).encloses p (w.lower s L (w.x s L d)) := by
  have hq := (X_ok h w).inv hx
  have hz := h.hL.mul hq
  have hc : ((half+pt 140000000000*(b.total*(w.X b).reciprocal))*
      (b.total*(w.X b).reciprocal).sq).encloses p (approx (L*(w.x s L d)⁻¹)) :=
    ((known_half p).add ((known p _ (by norm_num [val,unit])).mul hz)).mul hz.sq
  have hm : (pt (logLo w.log.root)+one-pt w.log.z*(w.X b).reciprocal-pt 578000000000).encloses
      p (val (logLo w.log.root)+1-val w.log.z*(w.x s L d)⁻¹-0.578) :=
    (((Form.const p _).add (known_one p)).sub ((Form.const p _).mul hq)).sub
      (known p _ (by norm_num [val,unit]))
  exact ((((known_two p).mul (hm.add hc)).sub (known p _ (by norm_num [val,unit]))).sub
    (h.hk.mul ((h.hL.mul (Form.const p _)).add ((Form.const p _).mul
      ((X_ok h w).sub h.hL))))).sub (w.price.linear h.hs)

theorem radial_le (hw : w.price.check b = true) (hl : w.log.check = true)
    (hj : chargeCheck w.jt w.jz = true) (hy : 2*L ≤ y) (hm : 0 ≤ w.lower s L y) :
    B s ≤ Transition.radial L (k s) y := by
  have hp := zero_lt_one.trans_le h.data.hl
  have hq : 0 < y := by linarith
  have hc := approx_le (div_nonneg hp.le hq.le) ((div_le_iff₀ hq).mpr (by linarith) :
    L/y ≤ 0.5)
  rw [div_eq_mul_inv] at hc
  have ha := line_sound hj ((y-L)/L) (div_nonneg (by linarith) hp.le)
  have ht := mul_le_mul_of_nonneg_left ha hp.le
  rw [mul_add,mul_left_comm L (val _),mul_div_cancel₀ _ hp.ne'] at ht
  have hk := k_pos h.data.pos
  simp only [lower] at hm
  rw [Transition.radial,div_eq_mul_inv L y]
  linarith only [hm,Price.sound h hw,lower_log hl hq,Radial.two_log,hc,
    mul_le_mul_of_nonneg_left ht hk.le]

end Shift

end Fixed
end Lieb
