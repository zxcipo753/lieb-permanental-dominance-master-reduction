module

public import LiebMasterReductionLean.FixedCap

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
namespace Box
def large (b : Box) := b.major+b.scale*(one-b.d.sq)
def small (b : Box) := b.d+b.scale*b.d.sq
def least (b : Box) (t : ℤ) :=
  let w := b.load+pt b.rh-Cap.form t b b.rh
  max (two*b.a*b.large).lo (two*b.a*(b.large+w)).lo

def den (b : Box) := one-two*b.d.sq
def off (b : Box) := (one+two*b.a*b.major)*b.den.reciprocal
def minor (b : Box) := b.d*b.off

end Box

namespace Located
variable {b : Box} {p : Point} {s L c d r u v : ℝ} (h : Located b p s L c d r u v)
include h

theorem large : b.large.encloses p (c+k s*c^2) := by
  rw [show c^2 = 1-d^2 by linarith only [h.data.hunit]]
  exact h.hc.add (h.hk.mul ((known_one p).sub h.hd.sq))

theorem small : b.small.encloses p (d+k s*d^2) :=
  h.hd.add (h.hk.mul h.hd.sq)

theorem least {t : ℤ} (ht : Cap.check t b = true) :
    val (b.least t) ≤ 2*coeff s*amount s c u := by
  have h₀ := (known_two p).mul h.ha
  have h₁ := h₀.mul h.large
  have h₂ := h₀.mul (h.large.add ((h.hK.add (Form.const p b.rh)).sub (Cap.linear h t b.rh)))
  unfold Box.least
  dsimp only
  have hp := h.ap
  rcases le_total (two*b.a*b.large).lo
      (two*b.a*(b.large+(b.load+pt b.rh-Cap.form t b b.rh))).lo with hh|hh
  · rw [max_eq_right hh]
    exact h₂.bounds.1.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Cap.major h ht) _) (by positivity))
  rw [max_eq_left hh]
  exact h₁.bounds.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.data.hu)
    (by positivity))

theorem off (hd : 0 < b.den.lo) : b.off.encloses p (offset s c d) := by
  rw [offset,div_eq_mul_inv]
  exact ((known_one p).add (((known_two p).mul h.ha).mul h.hc)).mul
    (((known_one p).sub ((known_two p).mul h.hd.sq)).inv hd)

theorem minor (hd : 0 < b.den.lo) : b.minor.encloses p (adjusted s c d) := h.hd.mul (h.off hd)

end Located

end Fixed
end Lieb
