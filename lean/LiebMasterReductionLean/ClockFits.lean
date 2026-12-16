module

public import LiebMasterReductionLean.ClockProgram

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
theorem fits : plan.Fits := by
  intro x hx n t Y ht hY hh
  change x+coeff n*threshold x+t ≤ x*Y at hh
  change minor x n t ≤ gain x (coeff n) Y
  by_cases hn : n < 360
  · let u := x*Y-(x+coeff n*threshold x)
    have hu : t ≤ u := by unfold u; linarith only [hh]
    have hp := coeff_pos n
    refine (minor_mono x hx n ht (ht.trans hu) hu).trans ?_
    have hg := (table_ok n).2 x hx (u/coeff n) (div_nonneg (ht.trans hu) hp.le)
    rw [Panel.Under,← coefficient_hit hn] at hg
    have he : height (coeff n) x (u/coeff n)/x = Y := by
      rw [height,mul_div_cancel₀ _ hp.ne',div_eq_iff hx.pos.ne']
      unfold u
      ring
    rw [he] at hg
    rw [minor,ite_eq_left hn]
    exact hg
  rw [minor,ite_eq_right hn,coeff,ite_eq_right hn]
  exact Far.tail_le hx hY _

def response (i j : ℕ) (a : ℝ) (n : ℕ) := a * atTime coeff j (i+n) / coeff n

theorem response_nn (i j n : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ response i j a n :=
  div_nonneg (mul_nonneg ha (plan.time_nn _ _)) (coeff_pos _).le

theorem eval_J (x : ℝ) (i j : ℕ) (a : ℝ) :
    plan.J x i j a = (∑ n ∈ Finset.range 360, mass n *
      (table n).eval x (response i j a n)) + continuation x := by
  refine (sum_minor x (fun n => a * atTime coeff j (i+n))).tsum_eq.trans ?_
  exact congrArg (· + continuation x) (Finset.sum_congr rfl fun n hn =>
    by rw [minor,ite_eq_left (Finset.mem_range.mp hn)];rfl)

theorem expanded (x : ℝ) (i j : ℕ) (a v : ℝ) :
    plan.J x i j (a*v) = (∑ n ∈ Finset.range 360, mass n *
      (table n).eval x (v*response i j a n)) + continuation x := by
  rw [eval_J]
  refine congrArg (· + continuation x) (Finset.sum_congr rfl fun n _ => ?_)
  rw [show response i j (a*v) n = v*response i j a n by unfold response; ring]

end Clock
end Lieb
