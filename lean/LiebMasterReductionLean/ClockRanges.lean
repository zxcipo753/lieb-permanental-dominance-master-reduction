module

public import LiebMasterReductionLean.ClockShape

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
theorem val_max (x y : ℤ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  rw [max_eq_left h,max_eq_left (val_le.mpr h)]

structure Range where
  lo : ℤ
  hi : ℤ

namespace Range
def holds (u : Range) (x : ℝ) := val u.lo ≤ x ∧ x ≤ val u.hi
def span (u v : Range) := max (u.hi - v.lo) (v.hi - u.lo)
def margin (a b c d : Range) := up (a.span b) (c.span d)

variable {a b c d : Range} {x y z t : ℝ}

theorem width (ha : a.holds x) (hb : b.holds y) : |x-y| ≤ val (a.span b) := by
  rw [span,val_max,val_sub,val_sub]
  have hh := sub_le_sub ha.2 hb.1
  have ht := sub_le_sub hb.2 ha.1
  rw [abs_eq_max_neg,neg_sub]
  exact max_le_max hh ht

theorem bounds (ha : a.holds x) (hb : b.holds y) (hc : c.holds z) (hd : d.holds t) :
    |(x-y)*(z-t)| ≤ val (margin a b c d) := by
  rw [abs_mul]
  exact (mul_le_mul (width ha hb) (width hc hd) (abs_nonneg _)
    ((abs_nonneg _).trans (width ha hb))).trans (le_up _ _)

def line (a : Range) (u : ℤ) := min (down a.lo u) (down a.hi u)

theorem line_le (ha : a.holds x) (hx : 0 ≤ x) {u : ℤ} (hu : val u ≤ y) :
    val (a.line u) ≤ x*y := by
  rw [line,val_min]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hx)
  rcases le_total 0 (val u) with h|h
  · exact (min_le_left _ _).trans ((down_le _ _).trans (mul_le_mul_of_nonneg_right ha.1 h))
  exact (min_le_right _ _).trans ((down_le _ _).trans (mul_le_mul_of_nonpos_right ha.2 h))
end Range

def mixUp (x a b : ℤ) :=
  ((unit-x)*a+(x-782500000000)*b)/(unit-782500000000)+1

theorem mix_up (x a b : ℤ) : mix (val x) (val a) (val b) ≤ val (mixUp x a b) := by
  refine le_trans (le_of_eq ?_) (ceil_div _ (by decide : 0 < unit-782500000000))
  unfold mix shape left blend val
  push_cast
  norm_num only [unit,Int.cast_ofNat]
  ring

def Line.high (l : Line) (q : ℤ) := l.c + up l.m q

theorem Line.high_correct (l : Line) (q : ℤ) : l.eval (val q) ≤ val (l.high q) := by
  rw [high,val_add]
  exact add_le_add le_rfl (le_up _ _)

def Panel.cost (p : Panel) (i j : ℕ) (x q : ℤ) :=
  mixUp x ((p.low.get i).high q) ((p.high.get j).high q)

theorem Panel.cost_le (p : Panel) (i j : ℕ) (x q : ℤ) (hx : validShape (val x)) :
    p.roof i j (val x) (val q) ≤ val (p.cost i j x q) :=
  (blend_le (normalized hx) (Line.high_correct _ _) (Line.high_correct _ _)).trans (mix_up _ _ _)

end Clock
end Lieb
