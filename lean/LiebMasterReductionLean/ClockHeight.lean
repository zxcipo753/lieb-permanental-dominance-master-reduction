module

public import LiebMasterReductionLean.ClockChord

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def height (k x q : ℝ) := x+k*threshold x+k*q

variable {x y a b k z c d q t : ℝ}
theorem height_gt (hx : validShape x) (hk : 0 < k) (hq : 0 ≤ q) :
    x < height k x q := by
  unfold height
  linarith only [mul_pos hk (zero_lt_one.trans_le hx.floor),mul_nonneg hk.le hq]

theorem height_pos (hx : validShape x) (hk : 0 < k) (hq : 0 ≤ q) : 0 < height k x q :=
  hx.pos.trans (height_gt hx hk hq)

theorem height_q (k x c d t : ℝ) :
    height k x (blend t c d) = blend t (height k x c) (height k x d) := by unfold height blend; ring

theorem height_x (k a b q : ℝ) (hk : 0 ≤ k) (ht : UnitWeight t) :
    blend t (height k a q) (height k b q) ≤ height k (blend t a b) q := by
  have hh : blend t (threshold a) (threshold b) ≤ threshold (blend t a b) := by
    unfold threshold
    refine le_min ((blend_le ht (min_le_left _ _) (min_le_left _ _)).trans_eq ?_)
      ((blend_le ht (min_le_right _ _) (min_le_right _ _)).trans_eq ?_) <;> unfold blend <;> ring
  unfold height
  unfold blend at *
  linarith only [mul_le_mul_of_nonneg_left hh hk]

theorem estimate_height (hx : validShape x) (hk : 0 < k) (hz : 1 < z) (hq : 0 ≤ q) :
    estimate k z x (height k x q) ≤ gain x k (height k x q/x) :=
  estimate_gain hx.pos hk.le hz ((one_lt_div hx.pos).mpr (height_gt hx hk hq))

theorem estimate_mono (hx : 0 < x) (hs : 0 ≤ tilt x k z)
    (ha : 0 < a) (hb : a ≤ b) : estimate k z x a ≤ estimate k z x b :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.log_le_log (div_pos ha hx) (div_le_div_of_nonneg_right hb hx.le)) le_rfl) hs)

theorem tilt_between (ha : 0 ≤ tilt a k z ∧ tilt a k z ≤ 4)
    (hb : 0 ≤ tilt b k z ∧ tilt b k z ≤ 4) (hl : a ≤ x) (hu : x ≤ b) :
    0 ≤ tilt x k z ∧ tilt x k z ≤ 4 := by
  obtain ⟨t,ht,rfl⟩ := interpolate hl hu
  rw [tilt_blend]
  exact ⟨(blend_const _ _).symm.le.trans (blend_le ht ha.1 hb.1),
    (blend_le ht ha.2 hb.2).trans_eq (blend_const _ _)⟩

namespace Panel

def roof (p : Panel) (i j : ℕ) (x q : ℝ) :=
  mix x ((p.low.get i).eval q) ((p.high.get j).eval q)

theorem roof_upper (p : Panel) (i j : ℕ) (hx : validShape x) (hq : q ≤ 28) :
    p.eval x q ≤ p.roof i j x q := by
  have ha := p.low.upper i q
  have hb := p.high.upper j q
  rw [axis_low hq] at ha hb
  exact blend_le (normalized hx) ha hb

theorem roof_x (p : Panel) (i j : ℕ) (a b q t : ℝ) :
    p.roof i j (blend t a b) q = blend t (p.roof i j a q) (p.roof i j b q) := mix_affine _ _ _ _ _

theorem roof_q (p : Panel) (i j : ℕ) (x c d t : ℝ) :
    p.roof i j x (blend t c d) = blend t (p.roof i j x c) (p.roof i j x d) := by
  unfold roof mix Line.eval blend
  ring

end Panel

end Clock
end Lieb
