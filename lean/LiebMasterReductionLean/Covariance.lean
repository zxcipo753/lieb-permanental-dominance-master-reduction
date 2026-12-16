module

public import LiebMasterReductionLean.Tangent
public import LiebMasterReductionLean.GeometricLoad

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


variable {I : Type} [Fintype I]

def covarianceIncrement (A : Matrix I I ℂ) (u : I → ℝ) (i : I) :=
  ∑ j, ‖A i j‖ ^ 2 * u j

/-- The scalar-cost consequence of Section 2 for a covariance increment
formed as a nonnegative combination of root projectors. -/
def CovarianceBound : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℂ),
    A.PosSemidef → (∀ i, A i i = 1) →
    ∀ u : I → ℝ, (∀ i, 0 ≤ u i) →
      (∑ i, (Panels.phi (covarianceIncrement A u i) - u i * Panels.J (covarianceIncrement A u i)))
        ≤ Real.log A.permanent.re

namespace Five
open Balance

theorem increment_eq {b : ℕ} (A : Pack 5 b) (x : Fin b → ℝ) (i : Fin b) (k : Fin 5) :
    covarianceIncrement A (fun r => coefficient (x r.1)) (i,k) = variance A x i k := by
  rw [covarianceIncrement,Fintype.sum_prod_type,variance]
  simp only [rowEnergy, Finset.sum_mul]
  rfl

theorem variance_of_covariance (h : CovarianceBound) : VarianceBound := by
  intro b _ A hA hu x hx he
  have hc := h _ A hA hu (fun r => coefficient (x r.1))
    (fun r => coefficient_nonneg (hx r.1))
  rw [Fintype.sum_prod_type] at hc
  simp only [increment_eq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4/5))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hv := Panels.packet_average (hx i) (variance_ge hu hx i) (variance_product hA hu hx he i)
  norm_num only [Nat.cast_ofNat] at hv
  linarith only [hv, Panels.scalar_gain (hx i)]

theorem quintic_of_covariance (h : CovarianceBound) : QuinticFifthNorm :=
  quintic_of_variance (variance_of_covariance h)

end Five
end Lieb
