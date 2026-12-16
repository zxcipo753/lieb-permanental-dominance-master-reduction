module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

public import LiebMasterReductionLean.WeakIncoming

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
open Filter
variable {n : ℕ} {M : Square n}

theorem gaussian_quad {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (z : Fin n → ℂ) :
    exp (-quad (diagReal v) z) * gaussian z = gaussian (dilate v z) := by
  rw [gaussian_sum,gaussian_sum,← mul_div_assoc,← exp_add,diag_quad]
  have he (i : Fin n) : ‖dilate v z i‖^2 = (1+v i)*‖z i‖^2 := scaled_norm (hv i) _
  simp_rw [he,add_mul,one_mul,Finset.sum_add_distrib]
  rw [← neg_add,add_comm]

theorem diag_laplace {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Mean (fun z => exp (-quad (diagReal v) z)) (∏ i, (1+v i))⁻¹ := by
  constructor
  · refine gaussian_integrable.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      simp_rw [diag_quad]
      exact Continuous.mul (by fun_prop) gaussian_cont
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (gaussian_pos _).le)]
    refine mul_le_of_le_one_left (gaussian_pos z).le (exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    rw [diag_quad]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)
  simp_rw [gaussian_quad hv]
  exact dilate_mass hv

theorem product_det (P : Trial n) : (1+P.T).det = ↑(∏ i, (1+P.t i)) := by
  have he : (1:Square n)+P.T = P.U.val * (1+diagReal P.t) * P.U.valᴴ := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
      show P.U.val*P.U.valᴴ = 1 from P.U.property.2]
    rfl
  have hd : (1:Square n)+diagReal P.t = diagReal (fun i => 1+P.t i) := by
    ext i j
    by_cases h : i=j <;> simp [h,diagReal]
  rw [he,det_mul_comm,← Matrix.mul_assoc,show P.U.valᴴ * P.U.val = 1 from P.U.property.1,
    Matrix.one_mul,hd,diagReal,det_diagonal,Complex.ofReal_prod]

/-- Laplace transform of a positive semidefinite Hermitian quadratic form,
including singular forms. -/
theorem quadratic (hm : M.PosSemidef) :
    Mean (fun z => exp (-quad M z)) ((1+M).det.re)⁻¹ := by
  obtain ⟨P,hP⟩ := Trial.of_psd hm
  rw [← hP,product_det,Complex.ofReal_re]
  have hc : Continuous (fun z => exp (-quad (diagReal P.t) z)) := by
    simp_rw [diag_quad]
    fun_prop
  have h := rotation (diag_laplace P.nn) hc P.U.valᴴ (by
    rw [conjTranspose_conjTranspose]; exact P.U.property.2)
  simp_rw [adjoint_form,conjTranspose_conjTranspose] at h
  exact h

end Laplace
end Lieb
