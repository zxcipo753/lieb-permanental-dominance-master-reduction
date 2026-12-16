module

public import LiebMasterReductionLean.Pairing

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

theorem norm_sq_complex (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem two_modulus_diag {A : Square 2} (hA : A.PosSemidef) :
    ((modulus A).permanent : ℂ) = A.permanent := by
  rw [perm_two, perm_two]
  change ((‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ : ℝ) : ℂ) = _
  rw [← hA.isHermitian.apply 1 0, norm_star, ← sq, Complex.ofReal_add, Complex.ofReal_mul,
    norm_cast hA.diag_nonneg, norm_cast hA.diag_nonneg, norm_sq_complex]

theorem two_modulus_le (X : Square 2) :
    (modulus X).permanent ^ 2 ≤ ‖X.permanent‖ ^ 2 + ‖X.det‖ ^ 2 := by
  rw [perm_two, perm_two, det_fin_two]
  let u := X 0 0 * X 1 1
  let v := X 0 1 * X 1 0
  change (‖X 0 0‖ * ‖X 1 1‖ + ‖X 0 1‖ * ‖X 1 0‖) ^ 2 ≤ ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2
  rw [← norm_mul, ← norm_mul]
  change (‖u‖ + ‖v‖) ^ 2 ≤ _
  rw [Complex.sq_norm (u + v), Complex.sq_norm (u - v),
    Complex.normSq_add, Complex.normSq_sub, Complex.normSq_eq_norm_sq u,
    Complex.normSq_eq_norm_sq v]
  linarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem trace_two_lower {A : Square 2} (hA : A.PosSemidef) (s : ℝ)
    (hd : ((s ^ 2 : ℝ) : ℂ) ≤ A.det) : ((2 * s : ℝ) : ℂ) ≤ A.trace := by
  let x := hA.isHermitian.eigenvalues 0
  let y := hA.isHermitian.eigenvalues 1
  have hx : 0 ≤ x := hA.eigenvalues_nonneg 0
  have hy : 0 ≤ y := hA.eigenvalues_nonneg 1
  rw [hA.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hd
  change ((s ^ 2 : ℝ) : ℂ) ≤ (x : ℂ) * (y : ℂ) at hd
  rw [← Complex.ofReal_mul] at hd
  have hxy : s ^ 2 ≤ x * y := Complex.re_le_re hd
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  change ((2 * s : ℝ) : ℂ) ≤ (x : ℂ) + (y : ℂ)
  rw [← Complex.ofReal_add]
  apply cast_mono
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (add_nonneg hx hy)
    (by linarith [sq_nonneg (x-y)])

open scoped MatrixOrder in
theorem trace_two_mul_lower {A B : Square 2} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (s : ℝ) (hd : ((s ^ 2 : ℝ) : ℂ) ≤ A.det * B.det) :
    ((2 * s : ℝ) : ℂ) ≤ (A * B).trace := by
  obtain ⟨U, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hu
  rw [hu, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc U A]
  apply trace_two_lower (hA.mul_mul_conjTranspose_same U) s
  rw [hu, Matrix.det_mul] at hd
  rw [Matrix.det_mul, Matrix.det_mul]
  exact hd.trans (le_of_eq (by ring))

def reflected (A : Square 2) : Square 2 :=
  Aᵀ.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)

theorem reflected_psd {A : Square 2} (hA : A.PosSemidef) :
    (reflected A).PosSemidef := hA.transpose.submatrix _

theorem reflected_det (A : Square 2) : (reflected A).det = A.det := by
  rw [reflected, det_submatrix_equiv_self, det_transpose]

theorem exchange_two_lower {B C X : Square 2} (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hd : ((‖X.det‖ ^ 2 : ℝ) : ℂ) ≤ B.det * C.det) :
    ((2 * ‖X.det‖ ^ 2 : ℝ) : ℂ) ≤ (Xᴴ * reflected B * X * reflected C).trace := by
  apply trace_two_mul_lower ((reflected_psd hB).conjTranspose_mul_mul_same X)
    (reflected_psd hC) _
  rw [det_mul, det_mul, reflected_det, reflected_det, det_conjTranspose]
  have hnn : (0 : ℂ) ≤ ((‖X.det‖ ^ 2 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩
  rw [Complex.ofReal_pow]
  refine (show ((‖X.det‖ ^ 2 : ℝ) : ℂ) ^ 2 ≤ _ from ?_)
  rw [sq]
  refine (mul_le_mul_of_nonneg_left hd hnn).trans (le_of_eq ?_)
  rw [norm_sq_complex]
  ring

end Lieb
