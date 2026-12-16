module

public import LiebMasterReductionLean.FixedEnvelope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
namespace Envelope
def loads (e : Envelope) (b : Box) :=
  b.scale * (b.major*pt e.first.b+pt e.first.m*(b.scale*(one-b.d.sq)+b.load)+
     b.d*pt e.second.b+pt e.second.m*(b.scale*b.d.sq))

def chargeLoss (e : Envelope) (b : Box) :=
  (b.a-b.minor)*(pt e.loss.b*(b.a+b.minor).reciprocal+two*pt e.loss.m*b.small)

def flat (e : Envelope) (b : Box) :=
  e.price.form b+e.norm.form (b.off+two*b.a.sq)+e.loads b+e.chargeLoss b

def delta (e : Envelope) (b : Box) :=
  b.scale*(pt e.second.m-pt e.first.m)+two*(b.a-b.minor)*pt e.loss.m

def low (e : Envelope) (b : Box) (j : ℤ) :=
  e.flat b + b.scale*pt e.first.m*pt j

def high (e : Envelope) (b : Box) (j : ℤ) :=
  e.low b j + e.delta b*Cap.form e.cap b j

variable {b : Box} {p : Point} {s L c d r u v : ℝ} {e : Envelope}
variable (h : Located b p s L c d r u v) (he : Good e b)
include h

theorem loads_ok (e : Envelope) : (e.loads b).encloses p (e.loadCharge s c d) := by
  rw [loadCharge,show c^2 = 1-d^2 by linarith only [h.data.hunit]]
  exact h.hk.mul ((((h.hc.mul (Form.const p _)).add
    ((Form.const p _).mul ((h.hk.mul ((known_one p).sub h.hd.sq)).add h.hK))).add
    (h.hd.mul (Form.const p _))).add ((Form.const p _).mul (h.hk.mul h.hd.sq)))

include he
theorem chargeLoss_ok : (e.chargeLoss b).encloses p (e.lossCharge s c d) := by
  rw [lossCharge,div_eq_mul_inv]
  exact (h.ha.sub (h.minor he.hd)).mul
    (((Form.const p _).mul ((h.ha.add (h.minor he.hd)).inv he.hi)).add
      (((known_two p).mul (Form.const p _)).mul h.small))

theorem flat_ok : (e.flat b).encloses p (e.constant s c d) :=
  (((e.price.linear h.hs).add (e.norm.linear ((h.off he.hd).add
    ((known_two p).mul h.ha.sq)))).add (loads_ok h e)).add (chargeLoss_ok h he)

theorem delta_ok : (e.delta b).encloses p (e.rate s c d) :=
  (h.hk.mul ((Form.const p _).sub (Form.const p _))).add
    (((known_two p).mul (h.ha.sub (h.minor he.hd))).mul (Form.const p _))

theorem low_ok (j : ℤ) :
    (e.low b j).encloses p (e.constant s c d+e.common s * val j) :=
  (flat_ok h he).add ((h.hk.mul (Form.const p _)).mul (Form.const p _))

theorem high_ok (j : ℤ) :
    (e.high b j).encloses p (e.constant s c d+e.common s * val j+
      e.rate s c d * Cap.limit e.cap s d (val j)) :=
  (low_ok h he j).add ((delta_ok h he).mul (Cap.linear h e.cap j))

end Envelope

end Fixed
end Lieb
