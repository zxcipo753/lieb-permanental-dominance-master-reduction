module

public import LiebMasterReductionLean.FixedLog
public import LiebMasterReductionLean.JointLoss

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open Panels

structure Line where
  b : ℤ
  m : ℤ

def Line.support (l : Line) := ∀ x : ℝ, 0 ≤ x → J x ≤ val l.b + val l.m*x

def chargeLine (t a : ℤ) : Line :=
  ⟨unit*((2*unit+t)*t-2*logLo a*(unit+t))/((unit+t)*t)+1,
   unit^2*((unit+t)*logHi (a+1)-unit*t)/(t^2*(unit+t))+1⟩

def chargeCheck (t a : ℤ) : Bool := decide (0 < t) && logCheck (unit+t) a

theorem line_sound {t a : ℤ} (h : chargeCheck t a = true) :
    (chargeLine t a).support := by
  simp only [chargeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp := h.1
  have hh := log_correct h.2
  rw [val_add,val_unit] at hh
  have hu := unit_pos
  have he := unit_z
  have ht : (0:ℝ) < t := by exact_mod_cast hp
  intro x hx
  refine Radial.charge_support (val_pos.mpr hp) hh.1 hh.2 ?_ ?_ hx
  · refine le_trans (le_of_eq ?_) (ceil_div _ (by positivity : 0 < (unit+t)*t))
    unfold val
    push_cast
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (ceil_div _ (by positivity : 0 < t^2*(unit+t)))
    unfold val
    push_cast
    field_simp

variable {s x u : ℝ} {l : Line}

theorem charge_le (hl : l.support) (hs : 0 < s) (hx : 0 < x) (hu : 0 ≤ u) :
    WeakAxis.charge s x u ≤ PairScale.k s*(x*val l.b+val l.m*(PairScale.k s*x^2+u)) := by
  have hk := PairScale.k_pos hs
  have h := hl (PairScale.k s*x+u/x) (by positivity)
  refine (mul_le_mul_of_nonneg_left h (mul_pos hk hx).le).trans_eq ?_
  field_simp

end Fixed
end Lieb
