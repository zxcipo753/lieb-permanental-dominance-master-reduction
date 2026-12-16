module

public import LiebMasterReductionLean.Law

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Reveal
variable {b : ℕ} {V : Matrix (Fin b) (Fin b) ℝ} {p : Perm (Fin b) → ℝ}

theorem term_cost (h : Law p V) (g : Perm (Fin b)) (i : Fin b) :
    p g * (Real.log (V i (g i)) - Real.log (calibrated p V i (g i))) =
      if g i = i then p g * (Real.log (V i i) - Real.log (home p i)/2)
      else p g * (Real.log (moving V i) - Real.log (1 - home p i)/2) := by
  rcases (h.nonneg g).eq_or_lt with hz|hg
  · simp [← hz]
  rw [calibrated, of_apply]
  split
  next he => rw [he, Real.log_sqrt (home_nonneg h i)]
  next he =>
    have ht := away_pos h hg he
    have hy := (home_dichotomy h i).2 ht
    have hx := h.supported g hg i
    rw [Real.log_mul (div_pos hx hy).ne' (Real.sqrt_pos.mpr ht).ne', Real.log_div hx.ne' hy.ne',
      Real.log_sqrt ht.le]
    ring

theorem expected_cost (h : Law p V) (i : Fin b) :
    ∑ g, p g * (Real.log (V i (g i)) - Real.log (calibrated p V i (g i))) =
      cost (V i i) (moving V i) (home p i) := by
  simp_rw [term_cost h]
  rw [Finset.sum_ite, ← Finset.sum_mul, ← Finset.sum_mul, away_sum h]
  unfold cost bernoulli home
  ring

theorem reveal_first (h : Law p V) :
    objective p V ≤ ∑ i, cost (V i i) (moving V i) (home p i) := by
  have he : (∑ i, cost (V i i) (moving V i) (home p i)) =
      objective p V - objective p (calibrated p V) := by
    simp_rw [← expected_cost h]
    rw [Finset.sum_comm, objective, objective, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  rw [he]
  linarith only [objective_nonpos (calibrated_law h) (calibrated_mass h)]

theorem relative_scaled {x y a : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (hp : 0 < x → 0 < y) :
    x * (2 * Real.log y - Real.log x - Real.log a) ≤ y^2 / a - x := by
  rcases hx.eq_or_lt with rfl|h
  · simpa using div_nonneg (sq_nonneg y) ha.le
  have hp' := hp h
  have he := relative_term h.le (div_nonneg (sq_nonneg y) ha.le)
    (fun _ => div_pos (pow_pos hp' 2) ha)
  rw [Real.log_div (pow_pos hp' 2).ne' ha.ne', Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he]

theorem cost_le {d z h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1)
    (hp : 0 < h → 0 < d) (hq : 0 < 1-h → 0 < z) :
    cost d z h ≤ Real.log (d^2 + z^2) / 2 := by
  have ha : 0 < d^2 + z^2 := by
    rcases hh.eq_or_lt with he|he
    · have := hq (by linarith)
      positivity
    · have := hp he
      positivity
  have he := add_le_add (relative_scaled hh ha hp)
    (relative_scaled (sub_nonneg.mpr hu) ha hq)
  have hc : d^2 / (d^2 + z^2) + z^2 / (d^2 + z^2) = 1 := by
    rw [← add_div, div_self ha.ne']
  unfold cost bernoulli
  linarith only [he,hc]

/-- Both inequalities of the reveal lemma for every permutation law
supported on positive products. Zero mass terms use the convention
given by real multiplication and the total real logarithm. -/
theorem reveal (h : Law p V) :
    objective p V ≤ ∑ i, cost (V i i) (moving V i) (home p i) ∧
    (∑ i, cost (V i i) (moving V i) (home p i)) ≤
      1/2 * ∑ i, Real.log ((V i i)^2 + (moving V i)^2) := by
  refine ⟨reveal_first h, ?_⟩
  rw [one_div, inv_mul_eq_div, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => cost_le
    (home_nonneg h i) (home_le_one h i) (home_dichotomy h i).1 (home_dichotomy h i).2

end Reveal
end Lieb
