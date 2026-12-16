module

public import LiebMasterReductionLean.MixedSites

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
open Panels
variable {d : ℕ} {K : Type} (P : Trial d)

def eval (M : Square d) (X : Matrix (Fin d) K ℂ) (i : K) : ℝ :=
  ((Xᴴ * M * X) i i).re

theorem eval_pos {M : Square d} (hm : M.PosSemidef) (X : Matrix (Fin d) K ℂ) (i : K) :
    0 ≤ eval M X i :=
  (Complex.nonneg_iff.mp ((hm.conjTranspose_mul_mul_same X).diag_nonneg (i:=i))).1

theorem eval_quad (M : Square d) (X : Matrix (Fin d) K ℂ) (i : K) :
    eval M X i = quad M (fun k => X k i) := by
  rw [eval,Matrix.mul_assoc]
  rfl

theorem eval_scale (M : Square d) (X : Matrix (Fin d) K ℂ) (i : K) (r : ℝ) :
    eval ((r:ℂ) • M) X i = r * eval M X i := by
  rw [eval,eval,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem eval_add (M N : Square d) (X : Matrix (Fin d) K ℂ) (i : K) :
    eval (M + N) X i = eval M X i + eval N X i := by
  rw [eval_quad,quad_add,eval_quad,eval_quad]

def direction (X : Matrix (Fin d) K ℂ) (i : K) := P.U.valᴴ *ᵥ (fun k => X k i)

theorem unit_dir {X : Matrix (Fin d) K ℂ} (hu : ∀ i, (Xᴴ*X) i i = 1) (i : K) :
    square (P.direction X i) = 1 := by
  rw [direction,← quad_one,adjoint_form,conjTranspose_conjTranspose,Matrix.mul_one,
    show P.U.val * P.U.valᴴ = 1 from P.U.property.2,quad_one]
  exact gram_unit hu i

theorem proj_point (X : Matrix (Fin d) K ℂ) (i : K) (z : Fin d → ℂ) :
    proj (fun k => X k i) (P.point z) = proj (P.direction X i) (dilate P.t z) := by
  rw [point,proj,proj,direction,star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]

theorem eval_mat (v : Fin d → ℝ) (X : Matrix (Fin d) K ℂ) (i : K) :
    eval (P.mat v) X i = inc (P.direction X i) v := by
  rw [eval_quad,mat,← conjTranspose_conjTranspose P.U.val]
  have he := adjoint_form P.U.valᴴ (diagReal v) (fun k => X k i)
  rw [conjTranspose_conjTranspose] at he
  simp only [conjTranspose_conjTranspose]
  rw [← he,diag_quad]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eval_nn (X : Matrix (Fin d) K ℂ) (i : K) : 0 ≤ eval P.T X i := by
  rw [T,eval_mat]
  exact inc_nonneg _ P.nn

theorem eval_charge {X : Matrix (Fin d) K ℂ} (hu : ∀ i, (Xᴴ*X) i i = 1) (i : K) :
    eval (P.mat (J ∘ P.t)) X i ≤ J (eval P.T X i) := by
  rw [eval_mat,T,eval_mat]
  exact J_average (fun k => ‖P.direction X i k‖^2) P.t (fun _ => sq_nonneg _) P.nn
    (P.unit_dir hu i)

theorem charge_le [Fintype K] {X : Matrix (Fin d) K ℂ} (hu : ∀ i, (Xᴴ*X) i i = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    P.charge ((r:ℂ) • (X * Xᴴ)) ≤ r * ∑ i, J (eval P.T X i) := by
  rw [charge,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Matrix.mul_assoc,trace_mul_comm X,Matrix.trace,
    Complex.re_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => P.eval_charge hu i) hr

end PairCov.Trial
end Lieb
