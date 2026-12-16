module

public import LiebMasterReductionLean.Variational

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

theorem expected_log_dilated {v : I → ℂ} (hv : square v = 1)
    {a : I → ℝ} (ha : ∀ k, 0 ≤ a k) :
    Integrable (fun z => log (U (inc v a) (‖proj v (dilate a z)‖^2)) * gaussian z) ∧
      (∫ z, log (U (inc v a) (‖proj v (dilate a z)‖^2)) * gaussian z) = phi (inc v a) := by
  obtain ⟨u,hu,he⟩ := tilt_direction hv ha
  simp_rw [he]
  have hl := log_law (inc_nonneg v ha)
  have hh := projection_law (g := fun w => log (U (inc v a) ((1+inc v a)*‖w‖^2))) hu hl.1
  exact ⟨hh.1,hh.2.trans hl.2⟩

variable {K : Type} [Fintype K] {v : K → I → ℂ} {a : I → ℝ}

def softened (v : K → I → ℂ) (a : I → ℝ) (z : I → ℂ) :=
  ∏ i, U (inc (v i) a) (‖proj (v i) z‖^2)

theorem expected_log_product (hv : ∀ i, square (v i) = 1) (ha : ∀ k, 0 ≤ a k) :
    Integrable (fun z => log (softened v a (dilate a z)) * gaussian z) ∧
      (∫ z, log (softened v a (dilate a z)) * gaussian z) = ∑ i, phi (inc (v i) a) := by
  have he (z) : log (softened v a (dilate a z)) =
      ∑ i, log (U (inc (v i) a) (‖proj (v i) (dilate a z)‖^2)) :=
    log_prod fun i _ => (U_pos (inc_nonneg (v i) ha) _).ne'
  have hl (i : K) := expected_log_dilated (hv i) ha
  simp_rw [he,Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun i _ => (hl i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hl i).1)]
  exact Finset.sum_congr rfl fun i _ => (hl i).2

/-- The covariance lower bound for the actual Gaussian integral, allowing
arbitrary finite ambient dimension and any number of unit roots. -/
theorem gaussian_bound (hv : ∀ i, square (v i) = 1) (ha : ∀ k, 0 ≤ a k) :
    exp ((∑ i, phi (inc (v i) a)) - ∑ k, (a k - log (1+a k))) ≤
      ∫ z, (∏ i, ‖proj (v i) z‖^2) * gaussian z := by
  have hx (i : K) := inc_nonneg (v i) ha
  have hp (z) : 0 < softened v a z :=
    Finset.prod_pos fun i _ => U_pos (hx i) _
  have hc : Continuous (softened v a) :=
    continuous_finsetProd _ fun i _ => (U_cont (hx i)).comp ((proj_cont (v i)).norm.pow 2)
  have hi : Integrable (fun z => softened v a z * gaussian z) := by
    unfold softened
    simpa only [blend,factor,Finset.mem_univ,ite_true] using
      blend_integrable hv hx Finset.univ
  obtain ⟨hl,he⟩ := expected_log_product hv ha
  have hh := variational ha hc hp hi hl
  rw [he] at hh
  exact hh.trans (regularization hv hx)

end Tilt
end Lieb
