module

public import LiebMasterReductionLean.ExpectedLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

theorem log_U_low {x t : ℝ} (hx : 0 ≤ x) (ht : x*t ≤ 1) :
    log (U x t) = x*t/(1+x) - log (1+x) := by
  rw [U,ite_eq_left ht,log_div (exp_pos _).ne' (by positivity),log_exp]

theorem log_U_high {x t : ℝ} (hx : 0 < x) (ht : 1 < x*t) :
    log (U x t) = log x + log t + 1/(1+x) - log (1+x) := by
  have hp : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans ht) hx.le
  rw [U,ite_eq_right ht.not_ge,log_div (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul hx.ne' hp.ne']

theorem U_line {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    log x + log t + 1/(1+x) - log (1+x) ≤ log (U x t) := by
  rcases le_or_gt (x*t) 1 with h|h
  · rw [log_U_low hx.le h, ← log_mul hx.ne' ht.ne',sub_le_sub_iff_right]
    have hh := log_le_sub_one_of_pos (mul_pos hx ht)
    field_simp
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hx.le (hh.trans (sub_nonpos.mpr h))]
  exact (log_U_high hx h).ge

theorem low_support {x s t : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (ht : 0 < t) :
    x*s/(1+x) + x*s/(1+x)*(log t - log s) ≤ x*t/(1+x) := by
  have he := log_le_sub_one_of_pos (div_pos ht hs)
  rw [log_div ht.ne' hs.ne'] at he
  field_simp at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he hx]

/-- The logarithm of U has supporting lines of slope in [0,1]
in the logarithm of the squared radius. -/
theorem U_support {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    ∃ a : ℝ, a ∈ Icc (0:ℝ) 1 ∧ ∀ t : ℝ, 0 < t →
      log (U x s) + a * (log t - log s) ≤ log (U x t) := by
  rcases hx.eq_or_lt with h|hp
  · subst x
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun _ _ => by simp [U_zero]⟩
  rcases le_or_gt (x*s) 1 with h|h
  · have hu : x*s/(1+x) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    refine ⟨x*s/(1+x),⟨by positivity,hu⟩,fun t ht => ?_⟩
    rw [log_U_low hx h]
    have haux (r : ℝ) (hr : 0 < r) :
        x*s/(1+x) + x*s/(1+x)*(log r-log s) ≤ x*r/(1+x) := by
      rcases hs.eq_or_lt with e|e
      · subst s; simp; positivity
      exact low_support hx e hr
    rcases le_or_gt (x*t) 1 with e|e
    · rw [log_U_low hx e]
      linarith only [haux t ht]
    apply le_trans _ (U_line hp ht)
    have hb := haux (1/x) (by positivity)
    rw [log_div one_ne_zero hp.ne',log_one,mul_one_div,div_self hp.ne'] at hb
    have hl := log_nonneg e.le
    rw [log_mul hp.ne' ht.ne'] at hl
    linarith only [hb,mul_le_mul_of_nonneg_right hu hl]
  have hs' : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans h) hx
  refine ⟨1,⟨zero_le_one,le_rfl⟩,fun t ht => ?_⟩
  rw [log_U_high hp h]
  linarith only [U_line hp ht]

theorem U_ratio {x s t : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (h : s ≤ t) :
    U x t / t ≤ U x s / s := by
  have ht := hs.trans_le h
  obtain ⟨a,ha,he⟩ := U_support hx ht.le
  apply (log_le_log_iff (div_pos (U_pos hx _) ht) (div_pos (U_pos hx _) hs)).mp
  rw [log_div (U_pos hx _).ne' ht.ne',log_div (U_pos hx _).ne' hs.ne']
  linarith only [he s hs,mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr (log_le_log hs h))]

end Tilt
end Lieb
