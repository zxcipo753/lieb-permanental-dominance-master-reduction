module

public import LiebMasterReductionLean.SmallCharge

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

open MeasureTheory _root_.Lieb.Affine

def quad (M : Square d) (z : Fin d → ℂ) := (star z ⬝ᵥ (M *ᵥ z)).re

theorem adjoint_form (U M : Square d) (z : Fin d → ℂ) :
    quad M (U *ᵥ z) = quad (Uᴴ * M * U) z := by
  rw [quad,quad,star_mulVec,← Matrix.dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,
    Matrix.mul_assoc]

theorem quad_one (z : Fin d → ℂ) : quad 1 z = square z := by
  rw [quad,one_mulVec,← show (square z:ℂ) = star z ⬝ᵥ z from square_cast _,Complex.ofReal_re]

theorem gaussian_invariant (U : Square d) (hu : Uᴴ * U = 1) (z : Fin d → ℂ) :
    gaussian (U *ᵥ z) = gaussian z := by
  rw [gaussian_sum,gaussian_sum,← square,← square,← quad_one,← quad_one,adjoint_form,
    Matrix.mul_one,hu]

theorem rotation {f : (Fin d → ℂ) → ℝ} {m : ℝ} (hf : Mean f m) (hc : Continuous f)
    (U : Square d) (hu : Uᴴ * U = 1) :
    Mean (fun z => f (U *ᵥ z)) m := by
  let L := U.mulVecLin.restrictScalars ℝ
  let R := Uᴴ.mulVecLin.restrictScalars ℝ
  have h (z) : R (L z) = z := by
    change Uᴴ *ᵥ (U *ᵥ z) = z
    rw [mulVec_mulVec,hu,one_mulVec]
  have hg (z) : gaussian (L z) = gaussian z := gaussian_invariant U hu z
  have hd := (linear_change L R h gaussian_cont gaussian_integrable).2
  simp_rw [hg,gaussian_total,mul_one] at hd
  obtain ⟨hi,he⟩ := linear_change L R h (f:=fun z => f z * gaussian z) (hc.mul gaussian_cont) hf.integrable
  simp_rw [hg] at hi he
  rw [← hd,one_mul,hf.value] at he
  exact ⟨hi,he⟩

end PairCov
end Lieb
