module

public import LiebMasterReductionLean.FixedMajor

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
/-- Rational support points for the price, normalizer, two charges,
and mixed resolvent. Each point has a separate integer validity test. -/
structure Envelope where
  price : Price
  norm : LogLine
  t₁ : ℤ
  z₁ : ℤ
  t₂ : ℤ
  z₂ : ℤ
  cap : ℤ
  A : ℤ
  t : ℤ

namespace Envelope
def first (e : Envelope) := chargeLine e.t₁ e.z₁
def second (e : Envelope) := chargeLine e.t₂ e.z₂
def loss (e : Envelope) := tangentLine e.A e.t

def check (e : Envelope) (b : Box) :=
  e.price.check b && e.norm.check && chargeCheck e.t₁ e.z₁ && chargeCheck e.t₂ e.z₂ &&
  Cap.check e.cap b && decide (0 < e.A) && decide (0 < e.t) && decide (e.A ≠ e.t) &&
  decide (e.A ≤ b.least e.cap) && decide (0 < b.den.lo) && decide (0 < (b.a+b.minor).lo)

structure Good (e : Envelope) (b : Box) : Prop where
  hp : e.price.check b = true
  hn : e.norm.check = true
  h₁ : e.first.support
  h₂ : e.second.support
  hc : Cap.check e.cap b = true
  ha : 0 < e.A
  ht : 0 < e.t
  he : e.A ≠ e.t
  hl : e.A ≤ b.least e.cap
  hd : 0 < b.den.lo
  hi : 0 < (b.a+b.minor).lo

theorem checked {e : Envelope} {b : Box} (h : e.check b = true) : Good e b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,h₁⟩,h₂⟩,hc⟩,ha⟩,ht⟩,he⟩,hl⟩,hd⟩,hi⟩ := h
  exact ⟨hp,hn,line_sound h₁,line_sound h₂,hc,ha,ht,he,hl,hd,hi⟩

def loadCharge (e : Envelope) (s c d : ℝ) :=
  k s * (c*val e.first.b+val e.first.m*(k s*c^2+base s d)+
         d*val e.second.b+val e.second.m*(k s*d^2))

def lossCharge (e : Envelope) (s c d : ℝ) :=
  (coeff s-adjusted s c d)*(val e.loss.b/(coeff s+adjusted s c d)+
     2*val e.loss.m*(d+k s*d^2))

def constant (e : Envelope) (s c d : ℝ) :=
  e.price.upper s+e.norm.upper (offset s c d+2*coeff s^2)+
  e.loadCharge s c d+e.lossCharge s c d

def common (e : Envelope) (s : ℝ) := k s*val e.first.m
def rate (e : Envelope) (s c d : ℝ) :=
  k s*(val e.second.m-val e.first.m)+2*(coeff s-adjusted s c d)*val e.loss.m

variable {b : Box} {p : Point} {s L c d r u v : ℝ} {e : Envelope}

theorem penalty_bound (h : Located b p s L c d r u v) (he : Good e b) :
    B s+penalty s c d u v ≤ e.constant s c d+e.common s*r+e.rate s c d*v := by
  have hk := k_pos h.data.pos
  have hd := h.data.dp
  have hv := h.data.hv
  have hp := h.ep
  have h₁ := Price.sound h he.hp
  have h₂ := LogLine.log_bound he.hn (show 0 < offset s c d+2*coeff s^2 by positivity)
  have h₃ := charge_le he.h₁ h.data.pos h.cp h.data.hu
  have h₄ := charge_le he.h₂ h.data.pos hd hv
  have ht := loss_line he.ha he.ht he.he
  have h₅ := loss_support h.ap h.bp h.ble (show 0 ≤ amount s d v by unfold amount; positivity)
    (val_pos.mpr he.ha) ((val_le.mpr he.hl).trans (h.least he.hc)) (val_pos.mpr he.ht) ht.1 ht.2
  refine (add_le_add h₁ (add_le_add (add_le_add (add_le_add h₂ h₃) h₄) h₅)).trans_eq ?_
  unfold constant loadCharge lossCharge rate common loss amount
  rw [show u = base s d+r-v by linarith only [h.data.ht]]
  ring

end Envelope

end Fixed
end Lieb
