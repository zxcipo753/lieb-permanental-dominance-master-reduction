module

public import LiebMasterReductionLean.LaplaceSwap

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Laplace
open Real Set Tilt MeasureTheory PairCov PairCov.Trial _root_.Lieb.Affine
variable {n : ℕ} (u v : Fin n → ℂ) {a b : ℝ}

def cols (u v : Fin n → ℂ) : Axis.Columns n := Matrix.of fun i j => ![u i,v i] j
def form (a b : ℝ) := cols u v * diagReal ![a,b] * (cols u v)ᴴ

def detGram := square u*square v - ‖proj u v‖^2

theorem det_bounds : 0 ≤ detGram u v ∧ detGram u v ≤ square u*square v :=
  ⟨sub_nonneg.mpr (projection_bound u v), sub_le_self _ (sq_nonneg _)⟩

theorem positive (ha : 0 ≤ a) (hb : 0 ≤ b) : (form u v a b).PosSemidef := by
  have h : (diagReal ![a,b]).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact cast_mono ha
    exact cast_mono hb
  exact h.mul_mul_conjTranspose_same _

theorem form_eval (a b : ℝ) (z : Fin n → ℂ) :
    quad (form u v a b) z = a*‖proj u z‖^2 + b*‖proj v z‖^2 := by
  have h : quad (form u v a b) z = quad (diagReal ![a,b]) ((cols u v)ᴴ *ᵥ z) := by
    rw [quad,quad,star_mulVec,conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
      mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,form,Matrix.mul_assoc]
  rw [h,diag_quad,Fin.sum_univ_two]
  rfl

theorem form_det (a b : ℝ) :
    (1+form u v a b).det = ↑(1+a*square u+b*square v+a*b*detGram u v) := by
  have h₀ : ((cols u v)ᴴ * cols u v) 0 0 = (square u:ℂ) := (square_cast u).symm
  have h₁ : ((cols u v)ᴴ * cols u v) 1 1 = (square v:ℂ) := (square_cast v).symm
  have h₂ : ((cols u v)ᴴ * cols u v) 0 1 = proj u v := rfl
  have h₃ : ((cols u v)ᴴ * cols u v) 1 0 = star (proj u v) := by
    rw [← h₂]
    exact ((posSemidef_conjTranspose_mul_self (cols u v)).isHermitian.apply 1 0).symm
  rw [form,det_one_add_mul_comm,← Matrix.mul_assoc,det_fin_two]
  simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (0:Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0),zero_add,diagReal,mul_diagonal,h₀,h₁,h₂,h₃]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,detGram,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,norm_sq_complex]
  ring

def energy (a b : ℝ) (z : Fin n → ℂ) := a*‖proj u z‖^2+b*‖proj v z‖^2
def denom (a b t : ℝ) :=
  1+t*a*square u+t*b*square v+t*a*(t*b)*detGram u v

theorem transform (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) :
    Mean (fun z => exp (-energy u v a b z*t)) (denom u v a b t)⁻¹ := by
  have h := quadratic (positive u v (mul_nonneg ht.le ha) (mul_nonneg ht.le hb))
  rw [form_det,Complex.ofReal_re] at h
  refine h.change ?_ rfl
  intro z
  rw [form_eval,energy]
  congr 1
  ring

theorem energy_cont (a b : ℝ) : Continuous (energy u v a b) :=
  (continuous_const.mul ((proj_cont u).norm.pow 2)).add
    (continuous_const.mul ((proj_cont v).norm.pow 2))

theorem energy_mean (a b : ℝ) :
    Mean (energy u v a b) (a*square u+b*square v) :=
  ((Mean.one_proj u).mul a).add ((Mean.one_proj v).mul b)

end Laplace
end Lieb
