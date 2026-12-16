module

public import LiebMasterReductionLean.AffineReplacement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairAxes
open Real Tilt
open Fock Marginal PairCov PairCov.Trial Axis
variable {d : ℕ}

namespace Spectrum
variable (a : Spectrum d) (v w : Fin d → ℝ)

theorem matrix_scale (r : ℝ) :
    a.matrix (fun i => r * v i) = (r:ℂ) • a.matrix v := by
  have he : diagReal (fun i => r * v i) = (r:ℂ) • diagReal v := by
    ext i j
    by_cases h : i = j <;> simp [h,diagReal]
  rw [matrix,matrix,he,Matrix.mul_smul,Matrix.smul_mul]

theorem matrix_sub :
    a.matrix (fun i => v i - w i) = a.matrix v - a.matrix w := by
  have he : diagReal (fun i => v i - w i) = diagReal v - diagReal w := by
    ext i j
    by_cases h : i = j <;> simp [h,diagReal]
  rw [matrix,matrix,matrix,he,Matrix.mul_sub,Matrix.sub_mul]

theorem matrix_mul :
    a.matrix (fun i => v i * w i) = a.matrix v * a.matrix w := by
  simp only [matrix,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc a.U.valᴴ a.U.val,show a.U.valᴴ * a.U.val = 1 from a.U.property.1,
    Matrix.one_mul,← Matrix.mul_assoc (diagReal v)]
  simp [diagReal,diagonal_mul_diagonal]

theorem matrix_psd (h : ∀ i, 0 ≤ v i) : (a.matrix v).PosSemidef :=
  (show (diagReal v).PosSemidef from posSemidef_diagonal_iff.mpr
    fun i => cast_mono (h i)).mul_mul_conjTranspose_same _

theorem matrix_le (h : ∀ i, w i ≤ v i) : (a.matrix v - a.matrix w).PosSemidef := by
  rw [← matrix_sub]
  exact a.matrix_psd _ fun i => sub_nonneg.mpr (h i)

theorem diagonal_density (X : Columns d) (hu : ∀ i, (Xᴴ * X) i i = 1)
    (hp : 0 < (Xᴴ*X).permanent.re) (he : a.matrix a.f = F X) :
    density X = ((Xᴴ*X).permanent.re:ℂ) • a.matrix (fun i => 2*a.f i ^ 2) := by
  have h : (↑(√(2*(Xᴴ*X).permanent.re)) : ℂ)^2 = (↑(Xᴴ*X).permanent.re:ℂ)*2 := by
    rw [← Complex.ofReal_pow,sq_sqrt (by positivity)]
    push_cast
    ring
  simp only [sq, matrix_scale,matrix_mul,he,F,density,Pairs.omitted_corr hu,transpose_transpose,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [Complex.ofReal_ofNat,← sq,inv_pow,h,← mul_assoc,mul_inv_cancel₀
    (by exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (by norm_num)),one_smul]
  simp only [Matrix.mul_assoc]

theorem replace (X : Columns d) (hu : ∀ i, (Xᴴ * X) i i = 1)
    (hp : 0 < (Xᴴ*X).permanent.re) (he : a.matrix a.f = F X)
    (hn : ∀ i, 0 ≤ v i) (ht : ∑ i, v i ≤ 1) (hm : ∀ i, v i ≤ 2*a.f i^2) :
    Below (site a v) (normalized X) := by
  refine site_below a v X hp hn ht ?_
  rw [a.diagonal_density X hu hp he,← smul_sub]
  exact (a.matrix_le _ _ hm).smul (cast_mono hp.le)

end Spectrum

end PairAxes
end Lieb
