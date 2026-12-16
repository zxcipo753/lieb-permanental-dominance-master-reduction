module

public import LiebMasterReductionLean.DuoEvaluation

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

open Trial
variable {x y : Index b}

def load (s : Index b → ℝ) (x y : Index b) (i : Fin 2) :=
  L A x * eval (Z.T s y) (Z.cols x) i

theorem load_nn (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (x y : Index b) (i : Fin 2) : 0 ≤ Z.load s x y i :=
  mul_nonneg (zero_le_one.trans (L_range hp hu x).1) (eval_pos (Z.T_psd h y) _ _)

theorem load_mean (s : Index b → ℝ) (x y : Index b) :
    (Z.load s x y 0 + Z.load s x y 1) / 2 = (Z.normal x * Z.T s y).trace.re := by
  rw [Z.normal_eq,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Matrix.mul_assoc,trace_mul_comm,
    Matrix.trace,Fin.sum_univ_two,diag_apply,diag_apply,Complex.add_re]
  unfold load eval
  ring

theorem eval_outer (X Y : Axis.Columns d) (i : Fin 2) :
    eval (Y*Yᴴ) X i = rowEnergy (Xᴴ*Y) i := by
  rw [eval,← Matrix.mul_assoc,Matrix.mul_assoc (Xᴴ * Y),
    show Yᴴ * X = (Xᴴ * Y)ᴴ by rw [conjTranspose_mul,conjTranspose_conjTranspose],
    Matrix.mul_apply,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [conjTranspose_apply,← norm_sq_complex,Complex.ofReal_re]

theorem L_product (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x y : Index b) :
    L A x * L A y / 2 = (√(p A x)*√(p A y))⁻¹ := by
  have hx := sqrt_pos.mpr (p_pos hp hu x)
  have hy := sqrt_pos.mpr (p_pos hp hu y)
  rw [L,L,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring_nf
  norm_num [sq_sqrt]

theorem load_large (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) (hy : 0.1 < s y)
    (i : Fin 2) :
    Z.load s x y i = k (s y) / (√(p A x)*√(p A y)) *
      rowEnergy (block (split A) (label x) (label y)) i := by
  have he : (Z.cols x)ᴴ * Z.cols y = block (split A) (label x) (label y) := by
    rw [cols,cols,← packet_gram,Z.gram]
  rw [load,Z.T_large hy,eval_scale,eval_outer,he,div_eq_mul_inv (k (s y)),← L_product hp hu x y]
  ring

theorem cross_rows (C : Square 2) :
    Pairs.weight C ^ 2 ≤ rowEnergy C 0 * rowEnergy C 1 := by
  simp only [Pairs.weight,perm_two,modulus,map_apply,rowEnergy,Fin.sum_univ_two]
  linarith only [sq_nonneg (‖C 0 0‖ * ‖C 1 0‖ - ‖C 0 1‖ * ‖C 1 1‖)]

theorem load_product (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x : Index b) (hy : 0.1 < s y) :
    (k (s y) * w A x y)^2 ≤ Z.load s x y 0 * Z.load s x y 1 := by
  rw [Z.load_large hp hu x hy,Z.load_large hp hu x hy,w,mul_mul_mul_comm,
    ← sq,← mul_div_assoc,mul_div_right_comm,mul_pow]
  exact mul_le_mul_of_nonneg_left (cross_rows _) (sq_nonneg _)

theorem load_small (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (e : x ≠ y) (hy : s y ≤ 0.1) :
    85/6 * k (s y) * psi A x y ≤ (Z.load s x y 0 + Z.load s x y 1)/2 := by
  rw [Z.load_mean,trace_mul_comm,T,ite_eq_left hy,Matrix.smul_mul,trace_smul,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,k_small hy]
  have ht := Z.d13 hp hu h e.symm hy
  rw [w_symm hp x y] at ht
  linarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (psi_le A x y) (by norm_num : (0:ℝ) ≤ 8.5)).trans ht) (h.nonneg y)]

end Duo.Axes
end Lieb
