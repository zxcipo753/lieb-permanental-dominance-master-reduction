module

public import LiebMasterReductionLean.LowCeiling

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def axis (u : Fin d → ℂ) := vecMulVec u (star u)

theorem axis_psd (u : Fin d → ℂ) : (axis u).PosSemidef :=
  posSemidef_vecMulVec_self_star u

theorem axis_trace (u : Fin d → ℂ) : (axis u).trace.re = square u := by
  rw [axis,trace_vecMulVec,dotProduct_comm,← show (square u : ℂ) = star u ⬝ᵥ u from square_cast _,Complex.ofReal_re]

theorem axis_value (u z : Fin d → ℂ) : quad (axis u) z = ‖proj u z‖^2 := by
  have he : axis u *ᵥ z = proj u z • u := by
    rw [axis,vecMulVec_mulVec]
    ext i
    simp [proj,mul_comm]
  rw [quad,he,dotProduct_smul,Matrix.star_dotProduct z u,smul_eq_mul,
    show star u ⬝ᵥ z = proj u z from rfl,Complex.star_def,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem quad_nn (hp : M.PosSemidef) (v) : 0 ≤ quad M v :=
  (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg v)).1

theorem proj_symmetric (hp : M.PosSemidef) (v z) :
    proj (M *ᵥ v) z = proj v (M *ᵥ z) := by
  rw [proj,star_mulVec,hp.isHermitian.eq,proj,dotProduct_mulVec]

def shadow (M : Square d) (v : Fin d → ℂ) :=
  M - (↑(quad M v)⁻¹ : ℂ) • axis (M *ᵥ v)

theorem shadow_psd (hp : M.PosSemidef) (ha : 0 < quad M v) :
    (shadow M v).PosSemidef := by
  let u := M *ᵥ v
  let a := (quad M v : ℂ)
  have hn : a ≠ 0 := by unfold a; exact_mod_cast ha.ne'
  let Q := 1 - a⁻¹ • vecMulVec v (star u)
  have h₁ : star v ᵥ* M = star u := by rw [show u = M *ᵥ v from rfl,star_mulVec,hp.isHermitian.eq]
  have h₂ : star v ⬝ᵥ u = a := (real_cast (hp.dotProduct_mulVec_nonneg v)).symm
  have h₃ : star a = a := by simp [a]
  have he : Qᴴ*M*Q = shadow M v := by
    unfold Q
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,conjTranspose_vecMulVec,
        star_star,star_inv₀,h₃,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,vecMulVec_mul,h₁,
        Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,mul_vecMulVec,
        Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
        Matrix.star_dotProduct u v,h₂,h₃]
    change M - a⁻¹ • axis u - a⁻¹ • (axis u - a⁻¹ • vecMulVec u (a • star u)) = _
    rw [show vecMulVec u (a • star u) = a • axis u by
      ext i j; simp [axis],inv_smul_smul₀ hn,sub_self,smul_zero,sub_zero]
    simp only [shadow,Complex.ofReal_inv,a,u]
  exact he ▸ hp.conjTranspose_mul_mul_same Q

end Low
end Lieb
