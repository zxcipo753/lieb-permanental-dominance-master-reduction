module

public import LiebMasterReductionLean.ClockTree
public import LiebMasterReductionLean.PairChargeSlope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Far
open Panels
def pointCheck (w : Anchor) (a : Angle) (k b : ℤ) :=
  w.check && a.check && decide (0 ≤ k) && decide (0 ≤ w.lo k a.x) &&
    decide (b ≤ w.lower k a.x + 4*a.price - up (w.hi k a.x) (logHi (w.r+1)))

theorem point_correct {w : Anchor} {a : Angle} {k b : ℤ} (h : pointCheck w a k b = true)
    {Y : ℝ} (hY : 1 < Y) : val b ≤ gain (val a.x) (val k) Y := by
  simp only [pointCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,ha⟩,hk⟩,hl⟩,hb⟩ := h
  have hx := (Angle.valid ha).pos
  have hp := val_nonneg.mpr hk
  have hg := Anchor.tilt_le hw hp hx.le
  have ht := (val_nonneg.mpr hl).trans hg.1
  have hz := Anchor.pos hw
  have hz' := Real.log_nonneg hz.le
  have hd := (mul_le_mul hg.2 (Anchor.logs hw).2 hz' (ht.trans hg.2)).trans (le_up _ _)
  have he := val_le.mpr hb
  rw [val_sub,val_add,val_four] at he
  refine le_trans ?_ (gain_support hx hp hz hY)
  have hi : gain (val a.x) (val k) (val w.z) =
      base (val a.x) (val k) (val w.z) + 4*log (val a.x) := by
    rw [gain,base,Real.log_mul hx.ne' (by linarith)]; ring
  rw [hi]
  linarith only [he,hd,Anchor.base_le hw hp hx.le,Angle.log_price ha,
    mul_nonneg ht (Real.log_nonneg hY.le)]

structure Limits where
  x : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Limits.Valid (p : Limits) :=
  0 < p.x ∧ ∀ Y, 1 < Y →
    p.a ≤ gain p.x 4 Y ∧ p.b ≤ gain p.x 6.44 Y ∧
      p.c ≤ gain p.x 12.08 Y ∧ p.d ≤ gain p.x 27.1 Y

def low : Limits := ⟨0.7825,-4.3543,-9.1122,-23.1701,-65.9001⟩
def high : Limits := ⟨1,-5.3617,-12.2992,-31.3653,-87.2491⟩

end Far

end Clock
end Lieb
