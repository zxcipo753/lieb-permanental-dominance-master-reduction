module

public import LiebMasterReductionLean.TiltFrame

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels

variable {I : Type} [Fintype I] [DecidableEq I]

theorem spectral_cost {A Y : Matrix I I ℂ} {a u : I → ℝ}
    (hu : ∀ i, 0 ≤ u i) (ha : ∀ k, 0 ≤ a k)
    (hg : Yᴴ * Y = A) (h : Y * diagReal u * Yᴴ = diagReal a)
    (hn : ∀ i, A i i = 1) :
    ∑ k, a k * J (a k) ≤ ∑ i, u i * J (covarianceIncrement A u i) := by
  calc
    _ = ∑ k, ∑ i, u i * (‖Y k i‖^2 * J (a k)) := by
      apply Finset.sum_congr rfl
      intro k _
      conv_lhs => lhs; rw [eigenvalue_eq h k]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum,variance_eq hg h i]
      apply mul_le_mul_of_nonneg_left _ (hu i)
      apply J_average _ _ (fun _ => sq_nonneg _) ha
      apply Complex.ofReal_injective
      rw [← sum_column, hg, hn, Complex.ofReal_one]

omit [DecidableEq I] in
theorem cost_formula (a : I → ℝ) :
    ∑ k, a k * J (a k) = ∑ k, (a k - Real.log (1+a k)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : a k = 0
  · simp [h]
  rw [J, mul_div_cancel₀ _ h]

end Tilt

/-- Section 2, equation (cov), written in an orthonormal eigenbasis
of the covariance increment. The roots are the columns of Y. -/
def GaussianTilt : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (Y : Matrix I I ℂ),
    (∀ i, (Yᴴ * Y) i i = 1) → ∀ a : I → ℝ, (∀ k, 0 ≤ a k) →
      (∑ i, Panels.phi (∑ k, ‖Y k i‖^2 * a k)) -
        (∑ k, (a k - Real.log (1+a k))) ≤ Real.log (Yᴴ * Y).permanent.re

theorem covariance_of_tilt (ht : GaussianTilt) : CovarianceBound := by
  intro I _ _ A hA hn u hu
  obtain ⟨Y,a,ha,hg,h⟩ := Tilt.diagonalize hA hu
  have hl := ht I Y (by rw [hg]; exact hn) a ha
  have he := Tilt.spectral_cost hu ha hg h hn
  rw [Tilt.cost_formula] at he
  rw [hg] at hl
  simp_rw [← Tilt.variance_eq hg h] at hl
  rw [Finset.sum_sub_distrib]
  exact (sub_le_sub_left he _).trans hl

theorem quintic_of_tilt (ht : GaussianTilt) : QuinticFifthNorm :=
  Five.quintic_of_covariance (covariance_of_tilt ht)

end Lieb
