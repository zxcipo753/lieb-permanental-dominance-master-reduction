module

public import LiebMasterReductionLean.JointSupport
public import LiebMasterReductionLean.WeakCriterion

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
open Laplace
variable {a b x y A t D T : ℝ}

/-- An upper support for the loss, affine in the minor-axis load. -/
theorem loss_support (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hy : 0 ≤ y) (hA : 0 < A) (hA' : A ≤ 2*a*x)
    (ht : 0 < t) (hD : t*(K A t-Laplace.slope A t) ≤ D) (hT : Laplace.slope A t ≤ T) :
    loss a b x y ≤ (a-b)*(D/(a+b)+2*T*y) := by
  let F := 2*(a+b)*y
  have hf : 0 ≤ F := by unfold F; positivity
  have h₁ := K_anti hA.le hf hA'
  have h₂ : F*K (2*a*x) F ≤ D+F*T := by
    refine (mul_le_mul_of_nonneg_left h₁ hf).trans ((K_tangent hA hf ht).trans ?_)
    linarith only [hD,mul_le_mul_of_nonneg_left hT hf]
  apply le_of_mul_le_mul_left _ (show 0 < a+b by positivity)
  rw [← mul_assoc (a+b) (a-b),mul_comm (a+b) (a-b),mul_assoc (a-b),
    mul_add (a+b),mul_div_cancel₀ _ (by positivity : a+b ≠ 0)]
  unfold loss
  unfold F at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hba)]

end WeakAxis
end Lieb
