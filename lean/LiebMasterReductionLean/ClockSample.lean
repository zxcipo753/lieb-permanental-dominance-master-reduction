module

public import LiebMasterReductionLean.ClockEntry

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
namespace Profile
def readLow (l : Line) (q : ℤ) : List Line → ℤ
  | [] => l.c + down l.m q
  | r::a => min (l.c + down l.m q) (readLow r q a)
def sample (p : Profile) (q : ℤ) := readLow p.first q p.rest

theorem read_le (l : Line) (q : ℤ) (a : List Line) :
    val (readLow l q a) ≤ low l (val q) a := by
  induction a generalizing l with
  | nil =>
    rw [readLow,low,val_add]
    exact add_le_add le_rfl (down_le _ _)
  | cons r a ih =>
    rw [readLow,val_min,low,val_add]
    exact min_le_min (add_le_add le_rfl (down_le _ _)) (ih r)

theorem sample_le (p : Profile) {q : ℤ} (hq : val q ≤ 28) :
    val (p.sample q) ≤ p.value (val q) := by
  rw [value,axis_low hq]
  exact read_le _ _ _
end Profile

def cap (q : ℤ) := max 0 (min q (28*unit))
def reward (q : ℤ) := min (down 420000000000 q) 1200000000000
def Panel.sample (p : Panel) (q : ℤ) : Entry :=
  ⟨p.low.sample (cap q),p.high.sample (cap q),reward (cap q)⟩

theorem reward_le (q : ℤ) : val (reward q) ≤ bonus (val q) := by
  rw [reward,val_min,bonus,show (1.2:ℝ) = val 1200000000000 by norm_num [val,unit],
    show (0.42:ℝ) = val 420000000000 by norm_num [val,unit]]
  exact min_le_min (down_le _ _) le_rfl

theorem Panel.sample_le {p : Panel} {x t y : ℝ} {q : ℤ}
    (h : p.Proved) (hx : validShape x) (ht : 1 ≤ t) (hy : 0 ≤ y) (hq : val q ≤ y) :
    (p.sample q).eval x (log t) ≤ p.eval x (t*y) := by
  have hc : val (cap q) ≤ 28 := by
    rw [cap,val_max,val_min,val_zero,show val (28*unit) = 28 by norm_num [val,unit]]
    exact max_le (by norm_num) (min_le_right _ _)
  have hh : val (cap q) ≤ y := by
    rw [cap,val_max,val_min,val_zero]
    exact max_le hy ((min_le_left _ _).trans hq)
  have hl : 0 ≤ val (cap q) := val_nonneg.mpr (le_max_left _ _)
  have hs := Panel.supported h.1 hx
  refine le_trans ?_ (hs.dilate hy ht)
  exact add_le_add ((blend_le (normalized hx) (p.low.sample_le hc)
    (p.high.sample_le hc)).trans (hs.mono hl hy hh))
    (mul_le_mul_of_nonneg_right ((reward_le _).trans (bonus_mono hh)) (Real.log_nonneg ht))

end Clock
end Lieb
