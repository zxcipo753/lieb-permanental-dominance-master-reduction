module

public import LiebMasterReductionLean.Covariance
public import LiebMasterReductionLean.Concavity

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
variable {I : Type} [Fintype I] [DecidableEq I]

def diagReal (u : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (u i : ℂ))

theorem diagonalize {A : Matrix I I ℂ} (hA : A.PosSemidef) {u : I → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    ∃ Y : Matrix I I ℂ, ∃ a : I → ℝ, (∀ k, 0 ≤ a k) ∧ Yᴴ * Y = A ∧
      Y * diagReal u * Yᴴ = diagReal a := by
  obtain ⟨X,hX⟩ := gram_factor hA
  have hp : (diagReal u).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by simp [hu i])
  have hs := hp.mul_mul_conjTranspose_same X
  let V := hs.isHermitian.eigenvectorUnitary
  let a := hs.isHermitian.eigenvalues
  let U : Matrix I I ℂ := V.val
  have h₁ : U * Uᴴ = 1 := V.property.2
  have h₂ : Uᴴ * U = 1 := V.property.1
  have ht : X * diagReal u * Xᴴ = U * diagReal a * Uᴴ := hs.isHermitian.spectral_theorem
  refine ⟨Uᴴ * X, a, hs.eigenvalues_nonneg, ?_, ?_⟩
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc U,h₁,
      Matrix.one_mul,hX]
  rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc _ Xᴴ, Matrix.mul_assoc Uᴴ, ht, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc,
    h₂, Matrix.one_mul,Matrix.mul_assoc,h₂,Matrix.mul_one]

theorem sum_row (Y : Matrix I I ℂ) (u : I → ℝ) (k : I) :
    (Y * diagReal u * Yᴴ) k k = ↑(∑ i, ‖Y k i‖^2 * u i) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagReal,mul_diagonal,conjTranspose_apply,Complex.star_def,
    mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

omit [DecidableEq I] in
theorem sum_column (Y : Matrix I I ℂ) (i : I) :
    (Yᴴ * Y) i i = ↑(∑ k, ‖Y k i‖^2) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem eigenvalue_eq {Y : Matrix I I ℂ} {a u : I → ℝ} (h : Y * diagReal u * Yᴴ = diagReal a)
    (k : I) : a k = ∑ i, ‖Y k i‖^2 * u i := by
  apply Complex.ofReal_injective
  rw [← sum_row,h,diagReal,diagonal_apply_eq]

theorem variance_eq {A Y : Matrix I I ℂ} {a u : I → ℝ} (hg : Yᴴ * Y = A)
    (h : Y * diagReal u * Yᴴ = diagReal a) (i : I) :
    covarianceIncrement A u i = ∑ k, ‖Y k i‖^2 * a k := by
  have he : A * diagReal u * Aᴴ = Yᴴ * diagReal a * Y := by
    rw [← hg,conjTranspose_mul,conjTranspose_conjTranspose,← h]
    simp only [Matrix.mul_assoc]
  apply Complex.ofReal_injective
  rw [covarianceIncrement,← sum_row,he,
    show Yᴴ * diagReal a * Y = Yᴴ * diagReal a * (Yᴴ)ᴴ by rw [conjTranspose_conjTranspose],
    sum_row]
  simp only [conjTranspose_apply,norm_star]

end Tilt
end Lieb
