module

public import LiebMasterReductionLean.FixedLinear

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
def G (s L d r : ℝ) := 2*coeff s*(L+k s+base s d+r)

def Z (more : Bool) (s L d r : ℝ) :=
  coeff s ^ 2 * (if more then extra s L d r else signal s L d r)

namespace Box

def first (b : Box) (j : ℤ) := two*(b.a*(b.N+b.load)+b.a*pt j)

def second (b : Box) (more : Bool) (j : ℤ) :=
  if more then b.a.sq*b.N*(b.N+two*(b.load+pt j))
  else (b.a*(b.N+b.load)).sq + pt 1820000000000*b.a.sq*b.N*pt j

variable {b : Box} {p : Point} {s L c d r u v : ℝ}
variable (h : Located b p s L c d r u v)
include h

theorem first_ok (j : ℤ) : (b.first j).encloses p (G s L d (val j)) := by
  rw [G,mul_assoc 2,mul_add (coeff s)]
  exact (known_two p).mul ((h.ha.mul (h.hN.add h.hK)).add (h.ha.mul (Form.const p j)))

theorem second_ok (more : Bool) (j : ℤ) :
    (b.second more j).encloses p (Z more s L d (val j)) := by
  unfold Z second
  split
  · rw [extra,← mul_assoc]
    exact (h.ha.sq.mul h.hN).mul (h.hN.add ((known_two p).mul (h.hK.add (Form.const p j))))
  · have he : coeff s ^2 * signal s L d (val j) =
        (coeff s*(L+k s+base s d))^2 + 1.82*coeff s^2*(L+k s)*val j := by
      unfold signal; ring
    rw [he]
    exact (h.ha.mul (h.hN.add h.hK)).sq.add ((((known p _ (by norm_num [val,unit])).mul
      h.ha.sq).mul h.hN).mul (Form.const p j))

end Box

namespace Envelope

def bounded (e : Envelope) (more : Bool) (s L c d r : ℝ) :=
  Floor (G s L d r) (Z more s L d r) (e.constant s c d+e.common s*r) ∧
  Floor (G s L d r) (Z more s L d r)
    (e.constant s c d+e.common s*r+e.rate s c d*Cap.limit e.cap s d r)

def endCheck (e : Envelope) (b : Box) (more : Bool) (j : ℤ) (w : Roots) :=
  rectCheck (b.first j) (b.second more j) (e.low b j) (e.high b j) w

theorem end_ok {e : Envelope} {b : Box} {p : Point} {s L c d r u v : ℝ}
    {more : Bool} {j : ℤ} {w : Roots} (h : Located b p s L c d r u v)
    (he : Good e b) (hw : e.endCheck b more j w = true) :
    e.bounded more s L c d (val j) :=
  rect_sound (Box.first_ok h j) (Box.second_ok h more j) (low_ok h he j) (high_ok h he j) hw
end Envelope

end Fixed
end Lieb
