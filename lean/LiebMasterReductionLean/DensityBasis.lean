module

public import LiebMasterReductionLean.Marginal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Marginal
open Tilt
variable {n d : ℕ}

theorem density_product (X Y : ArrayM d n) :
    (density X * density Y).trace = firstPrice (Xᴴ * X) (Xᴴ * Y) (Yᴴ * Y) := by
  simp only [density, firstPrice, Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [trace_mul_comm X]
  simp only [Matrix.mul_assoc]

theorem rotate_gram (X Y : ArrayM d n) {U : Square d} (hu : U * Uᴴ = 1) :
    (Uᴴ * X)ᴴ * (Uᴴ * Y) = Xᴴ * Y := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
    hu,Matrix.one_mul]

theorem density_basis (X : ArrayM d n) :
    ∃ U : Square d, ∃ a : Fin d → ℝ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ i, 0 ≤ a i) ∧ density (Uᴴ * X) = diagReal a := by
  have hp := density_psd X
  let V := hp.isHermitian.eigenvectorUnitary
  let U : Square d := V.val
  let a := hp.isHermitian.eigenvalues
  have hu : U * Uᴴ = 1 := V.property.2
  have hv : Uᴴ * U = 1 := V.property.1
  have he : density X = U * diagReal a * Uᴴ := hp.isHermitian.spectral_theorem
  refine ⟨U,a,hu,hv,hp.eigenvalues_nonneg,?_⟩
  have ht : density (Uᴴ * X) = Uᴴ * density X * U := by
    rw [density, density,rotate_gram _ _ hu,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [ht,he,← Matrix.mul_assoc,← Matrix.mul_assoc,hv, Matrix.one_mul,
    Matrix.mul_assoc,hv,Matrix.mul_one]

theorem rotate_metric (U : Square d) (Z : ArrayM d n) (u : Fin d → ℝ) :
    Zᴴ * (U * diagReal u * Uᴴ) * Z = (Uᴴ * Z)ᴴ * diagReal u * (Uᴴ * Z) := by
  simp only [Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]

theorem metric_positive {U : Square d} (hu : U * Uᴴ = 1)
    {u : Fin d → ℝ} (hp : ∀ i, 0 < u i) :
    (U * diagReal u * Uᴴ).PosDef := by
  have hd : (diagReal u).PosDef := posDef_diagonal_iff.mpr (fun i => by simp [hp i])
  refine hd.mul_mul_conjTranspose_same ?_
  intro x y h
  have he := congrArg (fun z => z ᵥ* Uᴴ) h
  simpa only [vecMul_vecMul,hu,vecMul_one] using he

theorem metric_inverse {U : Square d} (hu : U * Uᴴ = 1) (hv : Uᴴ * U = 1)
    {u : Fin d → ℝ} (hp : ∀ i, 0 < u i) :
    (U * diagReal u * Uᴴ)⁻¹ = U * diagReal (fun i => (u i)⁻¹) * Uᴴ := by
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ, hv, Matrix.one_mul,← Matrix.mul_assoc (diagReal _)]
  have he : diagReal (fun i => (u i)⁻¹) * diagReal u = 1 := by
    rw [diagReal,diagReal,diagonal_mul_diagonal]
    simp [fun i => (hp i).ne']
  rw [he, Matrix.one_mul, hu]

end Marginal
end Lieb
