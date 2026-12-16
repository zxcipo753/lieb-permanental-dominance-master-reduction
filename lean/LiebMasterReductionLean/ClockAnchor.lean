module

public import LiebMasterReductionLean.ClockRational

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
open Panels

structure Anchor where
  z : ℤ
  r : ℤ

namespace Anchor
def check (w : Anchor) := decide (unit < w.z) && logCheck w.z w.r

def lower (w : Anchor) (k x : ℤ) :=
  4*(logLo w.r + quot (corNum w.z) (30*w.z^5) - 578000000000 -
    up k (up x (quotUp (w.z-unit-logLo w.r) (w.z-unit))))

def lo (w : Anchor) (k x : ℤ) :=
  4*(unit - quotUp (drNum w.z) (2*w.z^5) -
    up k (up x (quotUp (slopeNum w.z (logHi (w.r+1))) ((w.z-unit)^2))))

def hi (w : Anchor) (k x : ℤ) :=
  4*(unit - quot (drNum w.z) (2*w.z^5) -
    down k (down x (quot (slopeNum w.z (logLo w.r)) ((w.z-unit)^2))))

variable {w : Anchor} {k x : ℤ} (h : w.check = true)
include h

theorem gt : unit < w.z := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
theorem pos : 1 < val w.z := val_unit ▸ val_lt.mpr (gt h)
theorem logs : val (logLo w.r) ≤ log (val w.z) ∧ log (val w.z) ≤ val (logHi (w.r+1)) :=
  log_correct (Bool.and_eq_true_iff.mp h).2

theorem base_le (hk : 0 ≤ val k) (hx : 0 ≤ val x) :
    val (w.lower k x) ≤ base (val x) (val k) (val w.z) := by
  have hp := unit_z.trans (gt h)
  have hc := (quot_le (corNum w.z) (by positivity : 0 < 30*w.z^5)).trans_eq (cor_eq hp)
  have hj := J_up (gt h) (logs h).1
  have hh := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hj hx).trans (le_up _ _)) hk).trans (le_up _ _)
  rw [lower,val_four,val_sub,val_sub,val_add,base,show val 578000000000 = 0.578 by norm_num [val,unit]]
  linarith only [hc,hh,(logs h).1]

theorem tilt_le (hk : 0 ≤ val k) (hx : 0 ≤ val x) :
    val (w.lo k x) ≤ tilt (val x) (val k) (val w.z) ∧
    tilt (val x) (val k) (val w.z) ≤ val (w.hi k x) := by
  have hp := unit_z.trans (gt h)
  have hc := (quot_le (drNum w.z) (by positivity : 0 < 2*w.z^5)).trans_eq (dr_eq hp)
  have hd := (dr_eq hp).ge.trans (le_quotUp _ (by positivity : 0 < 2*w.z^5))
  have hj := js_up (gt h) (logs h).2
  have hi := js_down (gt h) (logs h).1
  have hh := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hj hx).trans (le_up _ _)) hk).trans (le_up _ _)
  have hl := (down_le _ _).trans (mul_le_mul_of_nonneg_left
    ((down_le _ _).trans (mul_le_mul_of_nonneg_left hi hx)) hk)
  simp only [lo,Anchor.hi,val_four,val_sub,val_unit,tilt]
  constructor <;> linarith only [hc,hd,hh,hl]
end Anchor

end Clock
end Lieb
