module

public import LiebMasterReductionLean.LowSwap
public import LiebMasterReductionLean.LowPrimitive

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}

def Compare (H X : Weight d) :=
  ∀ s : ℝ, 0 ≤ s → ∃ m : ℝ, Mean (fun z => H z * exp (-(X z*s))) m ∧
    m ≤ expected H * ((1+s/4)^3)⁻¹

theorem integrated {t : ℝ} (ht : 0 < t) (h : Cone d H) (hc : Compare H X) :
    expected H * rational t ≤ ∫ z, probed H X z t := by
  obtain ⟨m,hm,he⟩ := hc (t^2) (sq_nonneg _)
  have hh : Mean (fun z => H z * diff (X z) t) ((t^2)⁻¹ * (expected H - m)) :=
    (((h.mean.sub hm).mul ((t^2)⁻¹)).change (fun z => by unfold diff; ring) rfl)
  have hi (z) : probed H X z t = H z * diff (X z) t * gaussian z := mul_right_comm _ _ _
  simp_rw [hi]
  rw [hh.value,rational_eq ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub (le_refl (expected H)) he)
    (show 0 ≤ (t^2)⁻¹ by positivity))
  exact le_of_eq (by ring)

theorem root_comparison (h : Cone d H) (hX : Cone d X) (hc : Compare H X) :
    expected H * (15 * √π / 32) ≤ expected (fun z => H z * √(X z)) := by
  have hp : 0 < √π := by positivity
  apply le_of_mul_le_mul_left _ hp
  have h₁ : IntegrableOn rational (Ioi 0) := by
    by_contra hi
    have hr := integral_rational
    rw [integral_undef hi] at hr
    linarith [pi_pos]
  have h₂ := probed_int h hX
  rw [← probed_value hX H,integral_integral_swap h₂]
  refine le_trans ?_ (integral_mono_ae (h₁.const_mul (expected H)) h₂.integral_prod_right ?_)
  · rw [integral_const_mul,integral_rational]
    exact le_of_eq (by linear_combination (15*expected H/32)*sq_sqrt pi_pos.le)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  exact integrated ht h hc

theorem sharp_constant : (0.69:ℝ) ≤ (15*√π / 32)^2 := by
  rw [div_pow,mul_pow,sq_sqrt pi_pos.le]
  linarith only [pi_gt_d4]

end Low
end Lieb
