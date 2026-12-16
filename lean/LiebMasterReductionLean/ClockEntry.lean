module

public import LiebMasterReductionLean.ClockTicks

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
/-- Two endpoint values and a common lower slope in the logarithm
of the multiplier. -/
structure Entry where
  a : ℤ
  b : ℤ
  slope : ℤ

namespace Entry
def eval (e : Entry) (x t : ℝ) := mix x (val e.a) (val e.b) + val e.slope*t
def add (e f : Entry) : Entry := ⟨e.a+f.a,e.b+f.b,e.slope+f.slope⟩
def zero : Entry := ⟨0,0,0⟩
def scale (w : Range) (e : Entry) : Entry := ⟨w.line e.a,w.line e.b,w.line e.slope⟩
def total (e : Entry) : Entry := e.add ⟨-47540000000,-62830000000,0⟩
def base (e : Entry) := min e.a e.b

theorem eval_add (e f : Entry) (x t : ℝ) : (e.add f).eval x t = e.eval x t + f.eval x t := by
  simp only [add,eval,val_add,mix,blend]
  ring

theorem eval_zero (x t : ℝ) : zero.eval x t = 0 := by simp [zero,eval,mix_const]

variable {x t r : ℝ} {w : Range}
theorem eval_scale (e : Entry) (hx : validShape x) (ht : 0 ≤ t) (hw : w.holds r) (hr : 0 ≤ r) :
    (scale w e).eval x t ≤ r*e.eval x t := by
  have ha := Range.line_le hw hr (le_refl (val e.a))
  have hb := Range.line_le hw hr (le_refl (val e.b))
  have hc := Range.line_le hw hr (le_refl (val e.slope))
  refine (add_le_add (blend_le (normalized hx) ha hb) (mul_le_mul_of_nonneg_right hc ht)).trans_eq ?_
  unfold eval mix blend
  ring

theorem eval_total (e : Entry) (hx : validShape x) (t : ℝ) :
    e.total.eval x t ≤ e.eval x t + continuation x := by
  rw [total,eval_add]
  refine add_le_add le_rfl (le_trans ?_ (Far.lower_le hx))
  rw [eval,val_zero,zero_mul,add_zero,Far.lower]
  norm_num [val,unit]

theorem base_le (e : Entry) (hx : validShape x) (t : ℝ) :
    val e.base + val e.slope*t ≤ e.eval x t := by
  have ha := val_le.mpr (min_le_left e.a e.b)
  have hb := val_le.mpr (min_le_right e.a e.b)
  exact add_le_add ((blend_const _ _).symm.le.trans (blend_le (normalized hx) ha hb)) le_rfl
end Entry

end Clock
end Lieb
