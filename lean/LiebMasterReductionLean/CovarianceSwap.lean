module

public import LiebMasterReductionLean.GaussianRotation

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

open MeasureTheory _root_.Lieb.Affine

theorem swap_matrix (M : Square d) :
    ∃ U : Square d, Uᴴ * U = 1 ∧ Uᴴ * (M * Mᴴ) * U = Mᴴ * M := by
  let h₁ := (posSemidef_self_mul_conjTranspose M).isHermitian
  let h₂ := (posSemidef_conjTranspose_mul_self M).isHermitian
  let V := h₁.eigenvectorUnitary.val
  let W := h₂.eigenvectorUnitary.val
  have h : h₁.eigenvalues = h₂.eigenvalues :=
    (h₁.eigenvalues_eq_eigenvalues_iff h₂).mpr (Matrix.charpoly_mul_comm _ _)
  have he : M * Mᴴ = V * diagReal h₂.eigenvalues * Vᴴ := by
    rw [← h]
    exact h₁.spectral_theorem
  have hv : Vᴴ * V = 1 := h₁.eigenvectorUnitary.property.1
  have hw : W * Wᴴ = 1 := h₂.eigenvectorUnitary.property.2
  refine ⟨V * Wᴴ,?_,?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,
      hv,Matrix.one_mul,hw]
  rw [he,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]
  rw [← Matrix.mul_assoc]
  exact h₂.spectral_theorem.symm

theorem mean_swap {f g : (Fin d → ℂ) → ℝ} {m : ℝ} (hf : Mean f m) (hc : Continuous f)
    (M : Square d) (r : ℝ)
    (he : ∀ z, f z = log (r + quad (M * Mᴴ) z))
    (hg : ∀ z, g z = log (r + quad (Mᴴ * M) z)) : Mean g m := by
  obtain ⟨U,hu,hv⟩ := swap_matrix M
  exact (rotation hf hc U hu).change (fun z => by rw [he,hg,adjoint_form,hv]) rfl

theorem quad_add (M N : Square d) (z : Fin d → ℂ) :
    quad (M+N) z = quad M z + quad N z := by
  rw [quad,quad,quad,add_mulVec,dotProduct_add,Complex.add_re]

theorem diag_quad (b : Fin d → ℝ) (z : Fin d → ℂ) :
    quad (diagReal b) z = ∑ i, b i * ‖z i‖^2 := by
  rw [quad,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagReal,mulVec_diagonal,Pi.star_apply,mul_left_comm,mul_comm (star _),
    ← norm_sq_complex,← Complex.ofReal_mul,Complex.ofReal_re]

theorem quad_Y (H : Square d) (z : Fin d → ℂ) :
    quad (H * Hᴴ) z = Y (fun j i => H i j) z := by
  have he := adjoint_form Hᴴ 1 z
  rw [quad_one,conjTranspose_conjTranspose,Matrix.mul_one] at he
  exact he.symm

end PairCov
end Lieb
