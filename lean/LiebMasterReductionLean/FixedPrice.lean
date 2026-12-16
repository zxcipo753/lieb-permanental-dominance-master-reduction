module

public import LiebMasterReductionLean.FixedData

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
structure LogLine where
  z : ℤ
  root : ℤ

namespace LogLine
def check (l : LogLine) := logCheck l.z l.root
def slope (l : LogLine) : ℤ := unit^2/l.z+1
def intercept (l : LogLine) : ℤ := logHi (l.root+1)-unit

def upper (l : LogLine) (x : ℝ) := val l.intercept + val l.slope*x
def form (l : LogLine) (x : Form) := pt l.intercept+pt l.slope*x

theorem linear (l : LogLine) {x : Form} {p : Point} {v : ℝ} (hx : x.encloses p v) :
    (l.form x).encloses p (l.upper v) :=
  (Form.const p _).add ((Form.const p _).mul hx)

theorem log_bound {l : LogLine} {x : ℝ} (h : l.check = true) (hx : 0 < x) :
    log x ≤ l.upper x := by
  have hu := unit_pos
  have hh := (log_correct h).2
  simp only [check,logCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,he⟩,_⟩ := h
  have hz : 0 < l.z :=
    pos_of_mul_pos_left ((pow_pos (unit_z.trans_le hl) 32).trans_le he) (by have := unit_z; positivity)
  have hp := val_pos.mpr hz
  have hm : 1 / val l.z ≤ val l.slope := by
    refine le_trans (le_of_eq ?_) (ceil_div (unit^2) hz)
    have ht : (0:ℝ) < l.z := by exact_mod_cast hz
    unfold val
    push_cast
    field_simp
  have h₁ := log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h₁
  rw [div_eq_mul_one_div] at h₁
  rw [upper,intercept,val_sub,val_unit]
  linarith only [hh,h₁,mul_le_mul_of_nonneg_right hm hx.le]
end LogLine

structure Price where
  sigma : ℤ
  line : LogLine

namespace Price

def check (e : Price) (b : Box) :=
  decide (0 ≤ b.sl) && decide (0 ≤ e.sigma) &&
  decide (unit^7 ≤ e.sigma^3*(unit^2+2*b.sl^2)^2) && e.line.check

def upper (e : Price) (s : ℝ) := e.line.upper (1+val e.sigma*s^4)*(1/2)
def form (e : Price) (b : Box) := e.line.form (one+pt e.sigma*b.s.sq.sq)*half

variable {b : Box} {p : Point} {s L c d r u v : ℝ}
theorem linear (e : Price) (hs : b.s.encloses p s) :
    (e.form b).encloses p (e.upper s) := by
  rw [upper,show s^4 = (s^2)^2 by ring]
  exact (e.line.linear ((known_one p).add ((Form.const p _).mul hs.sq.sq))).mul (known_half p)

theorem sound {e : Price} (h : Located b p s L c d r u v) (he : e.check b = true) :
    B s ≤ e.upper s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨hp,hu⟩,hσ⟩,hl⟩ := he
  have hs := val_nonneg.mpr hu
  have hc : 1 ≤ val e.sigma ^ 3*(1+2*(val b.sl)^2)^2 := by
    have hn := unit_pos
    unfold val
    field_simp
    exact_mod_cast hσ
  have hh := Transition.price_fourth (val_nonneg.mpr hp) h.inside.1
    (by linarith only [h.data.hi]) hs hc
  rw [PairScale.B,upper,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right ((Real.log_le_log (by positivity)
    (add_le_add_right hh 1)).trans (LogLine.log_bound hl (by positivity))) (by norm_num)
end Price

end Fixed
end Lieb
