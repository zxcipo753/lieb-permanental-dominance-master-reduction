module

public import LiebMasterReductionLean.ClockRanges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def logs (r : ℤ) : Range := ⟨logLo r,logHi (r+1)⟩
def Anchor.sl (w : Anchor) (k : ℤ) (a : Angle) : Range := ⟨w.lo k a.x,w.hi k a.x⟩
def Anchor.corner (w : Anchor) (k : ℤ) (a : Angle) (r : ℤ) :=
  w.lower k a.x + 4*a.price + (w.sl k a).line (logLo r-logHi (w.r+1))

structure Witness where
  a : Angle
  b : Angle
  w : Anchor
  i : ℕ
  j : ℕ

namespace Witness
def spanCheck (v : Witness) (k : ℤ) (a : Angle) :=
  decide (0 ≤ v.w.lo k a.x) && decide (v.w.hi k a.x ≤ 4*unit)
def check (v : Witness) (k : ℤ) :=
  v.a.check && v.b.check && v.w.check && v.spanCheck k v.a && v.spanCheck k v.b

variable {v : Witness} {k q r : ℤ} {a : Angle}

theorem span_ok (ha : a.check = true) (hw : v.w.check = true)
    (hh : v.spanCheck k a = true) (hk : 0 ≤ val k) :
    0 ≤ tilt (val a.x) (val k) (val v.w.z) ∧ tilt (val a.x) (val k) (val v.w.z) ≤ 4 := by
  have ht := Anchor.tilt_le hw hk (Angle.valid ha).pos.le
  simp only [spanCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  refine ⟨(val_nonneg.mpr hh.1).trans ht.1,ht.2.trans ((val_le.mpr hh.2).trans_eq ?_)⟩
  rw [val_four,val_unit,mul_one]

theorem corner_ok (ha : a.check = true) (hw : v.w.check = true) (hk : 0 ≤ val k)
    (hh : v.spanCheck k a = true)
    (hr : chordCheck (raw a.x k q) (divisor a.x) r = true) :
    val (v.w.corner k a r) ≤ estimate (val k) (val v.w.z) (val a.x)
      (height (val k) (val a.x) (val q)) := by
  have ht := span_ok ha hw hh hk
  have hx := (Angle.valid ha).pos.le
  have hl := a.Y_log ha hr
  rw [Anchor.corner,val_add,val_add,val_four]
  refine add_le_add (add_le_add (Anchor.base_le hw hk hx)
    (mul_le_mul_of_nonneg_left (Angle.log_price ha) (by norm_num))) ?_
  exact Range.line_le (a:=v.w.sl k a) (Anchor.tilt_le hw hk hx) ht.1
    (by rw [val_sub]; exact sub_le_sub hl.1 (Anchor.logs hw).2)

theorem slopes {p : Panel} (h : v.check p.coeff = true) (hk : 0 ≤ val p.coeff) :
    p.Slopes (val v.w.z) (val v.a.x) (val v.b.x) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hw⟩,hl⟩,hr⟩ := h
  exact ⟨span_ok ha hw hl hk,span_ok hb hw hr hk⟩
end Witness

end Clock
end Lieb
