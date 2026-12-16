module

public import LiebMasterReductionLean.ClockProfile

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def blend (t a b : ℝ) := (1-t)*a+t*b
def left : ℝ := 0.7825
def shape (x : ℝ) := (x-left)/(1-left)
def mix (x a b : ℝ) := blend (shape x) a b
def UnitWeight (t : ℝ) := 0 ≤ t ∧ t ≤ 1

variable {t a b c d x : ℝ}

theorem normalized (hx : validShape x) : UnitWeight (shape x) := by
  unfold UnitWeight shape left
  constructor <;> norm_num <;> linarith only [hx.1,hx.2]

theorem reconstruct (x : ℝ) : mix x left 1 = x := by
  unfold mix shape left blend
  ring

theorem interpolate (ha : a ≤ x) (hb : x ≤ b) : ∃ t, UnitWeight t ∧ x = blend t a b := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [blend] using le_antisymm (hb.trans_eq h.symm) ha⟩
  have hp := sub_pos.mpr h
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_one hp).mpr (by linarith)⟩,?_⟩
  unfold blend
  field_simp
  ring

theorem blend_le (ht : UnitWeight t) (hac : a ≤ c) (hbd : b ≤ d) : blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hbd ht.1)

theorem blend_range (ht : UnitWeight t) (hab : a ≤ b) :
    a ≤ blend t a b ∧ blend t a b ≤ b := by
  unfold blend
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hab ht.1],
    by linarith only [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr ht.2)]⟩

theorem log_blend (ht : UnitWeight t) (ha : 0 < a) (hb : 0 < b) :
    blend t (log a) (log b) ≤ log (blend t a b) :=
  WeakAxis.log_mix ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem mix_affine (t a b c d : ℝ) :
    mix (blend t a b) c d = blend t (mix a c d) (mix b c d) := by
  simp only [mix,shape,blend]; ring

theorem blend_const (t a : ℝ) : blend t a a = a := by unfold blend; ring
theorem mix_const (x a : ℝ) : mix x a a = a := blend_const _ _

structure Panel where
  coeff : ℤ
  low : Profile
  high : Profile

namespace Panel
def valid (p : Panel) := decide (0 < p.coeff) && p.low.valid && p.high.valid
def eval (p : Panel) (x q : ℝ) := mix x (p.low.value q) (p.high.value q)
theorem supported {p : Panel} (hp : p.valid = true) (hx : validShape x) :
    Supported (p.eval x) := by
  simp only [valid,Bool.and_eq_true] at hp
  have h := normalized hx
  exact supported_mix (Profile.supported hp.1.2) (Profile.supported hp.2)
    (sub_nonneg.mpr h.2) h.1 (by ring)
theorem positive {p : Panel} (hp : p.valid = true) : 0 < val p.coeff := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact val_pos.mpr hp.1.1
end Panel

end Clock
end Lieb
