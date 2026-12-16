module

public import LiebMasterReductionLean.ClockTraversal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def fixedRay (q : ℤ) : Stepper where
  stop _ := 360
  sample _ := q

def fixedEntry (q : ℤ) := ((fixedRay q).run 360).total

theorem ray_price {q : ℤ} {x s t : ℝ}
    (hx : validShape x) (hs : 0 ≤ s) (hq : val q ≤ s) (ht : 1 ≤ t) :
    val (fixedEntry q).base + val (fixedEntry q).slope*log t ≤ plan.J x 0 0 (s*t) := by
  refine Entry.price (Stepper.sound le_rfl ?_) hx ht
  intro l hl
  refine ⟨hl,?_⟩
  intro n _ _ _ _
  rw [response,atTime_self,mul_div_cancel_right₀ _ (coeff_pos _).ne']
  exact ⟨hs,hq⟩

def costCheck (b r e : ℤ) :=
  chordCheck (unit^2+b^2) (unit^2) r && decide (logHi (r+1) ≤ e+e)

theorem cost_correct {b r e : ℤ} (h : costCheck b r e = true)
    {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ val b) : Toll.A u ≤ val e := by
  simp only [costCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc := (chord_correct h.1).2
  rw [show ((unit^2+b^2 : ℤ) : ℝ)/((unit^2 : ℤ) : ℝ) = 1+val b^2 by
    have := unit_pos
    push_cast
    rw [val,div_pow,add_div,div_self (by positivity)]] at hc
  have he := val_le.mpr h.2
  rw [val_add] at he
  have hl := log_le_log (by positivity : 0 < 1+u^2)
    (add_le_add (le_refl 1) (pow_le_pow_left₀ hu hb 2))
  rw [Toll.A,log_sqrt (by positivity)]
  linarith only [hl,hc,he]

def baseCheck (a b q r : ℤ) :=
  (decide (q ≤ a) || decide (q^2 ≤ a*unit)) && costCheck b r (fixedEntry q).base

theorem base_correct {a b q r : ℤ} (h : baseCheck a b q r = true)
    {x u : ℝ} (hx : validShape x) (hu : 0 ≤ u) (ha : val a ≤ u) (hb : u ≤ val b) :
    Toll.A u ≤ plan.J x 0 0 (max (√u) u) := by
  simp only [baseCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hq : val q ≤ max (√u) u := by
    rcases h.1 with he|he
    · exact le_max_of_le_right ((val_le.mpr he).trans ha)
    refine le_max_of_le_left (le_sqrt_of_sq_le (le_trans ?_ ha))
    rw [val,val,div_pow]
    have := unit_pos
    field_simp
    rw [mul_comm a unit] at he
    exact_mod_cast he
  have hh := ray_price hx (hu.trans (le_max_right _ _)) hq (le_refl 1)
  rw [log_one,mul_zero,add_zero,mul_one] at hh
  exact (cost_correct h.2 hu hb).trans hh

end Clock
end Lieb
