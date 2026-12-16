module

public import LiebMasterReductionLean.FixedSubdivision

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
structure Shift where
  t : ℤ
  price : Price
  log : LogLine
  jt : ℤ
  jz : ℤ

namespace Shift
open Panels
def x (w : Shift) (s L d : ℝ) := L+k s+base s d+val w.t
def X (w : Shift) (b : Box) := b.N+b.load+pt w.t

def gap (w : Shift) (b : Box) :=
  pt 1820000000000*b.N*pt b.rl-pt w.t*(two*(b.N+b.load)+pt w.t)
def above (w : Shift) (b : Box) :=
  decide (0 ≤ (w.X b-two*b.total).lo) &&
    (decide (w.t = 0) || decide (0 ≤ (w.gap b).lo))

variable {b : Box} {p : Point} {s L c d r u v : ℝ} {w : Shift}
variable (h : Located b p s L c d r u v)

include h in
theorem X_ok (w : Shift) : (w.X b).encloses p (w.x s L d) :=
  (h.hN.add h.hK).add (Form.const p _)

include h in
theorem bounds (hw : w.above b = true) :
    2*L ≤ w.x s L d ∧ (w.x s L d)^2 ≤ WeakAxis.signal s L d r := by
  simp only [above,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hw
  have ht := ((X_ok h w).sub ((known_two p).mul h.hL)).bounds.1
  have hk := k_pos h.data.pos
  have hl := zero_lt_one.trans_le h.data.hl
  have hv := h.data.hr
  refine ⟨sub_nonneg.mp ((val_nonneg.mpr hw.1).trans ht),?_⟩
  rcases hw.2 with he|he
  · rw [x,he,val_zero,add_zero,WeakAxis.signal]
    exact le_add_of_nonneg_right (by positivity)
  have h₀ : (w.gap b).encloses p
      (1.82*(L+k s)*val b.rl-val w.t*(2*(L+k s+base s d)+val w.t)) :=
    (((known p _ (by norm_num [val,unit])).mul h.hN).mul (Form.const p _)).sub
      ((Form.const p _).mul (((known_two p).mul (h.hN.add h.hK)).add (Form.const p _)))
  have hh := (val_nonneg.mpr he).trans h₀.bounds.1
  unfold x WeakAxis.signal
  linarith only [hh,mul_le_mul_of_nonneg_left h.inside.2.2.2.2.1 (show 0 ≤ L+k s by positivity)]

def approx (z : ℝ) := (1/2+0.14*z)*z^2

theorem approx_le {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 0.5) : approx z ≤ correction z := by
  unfold approx
  refine le_trans (le_of_eq ?_) (Transition.correction_line hl hl hu)
  unfold Transition.intercept Transition.der
  ring

theorem lower_log {l : LogLine} {y : ℝ} (hc : l.check = true) (hy : 0 < y) :
    val (logLo l.root)+1-val l.z*y⁻¹ ≤ Real.log y := by
  have hl := (log_correct hc).1
  simp only [LogLine.check,logCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp := (pow_pos (unit_z.trans_le hc.1.1) 32).trans_le hc.1.2
  have hz := val_pos.mpr (pos_of_mul_pos_left hp (by have := unit_z; positivity))
  have he := log_le_sub_one_of_pos (div_pos hz hy)
  rw [Real.log_div hz.ne' hy.ne',div_eq_mul_inv] at he
  linarith only [he,hl]
end Shift

end Fixed
end Lieb
