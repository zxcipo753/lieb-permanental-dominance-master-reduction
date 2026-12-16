module

public import LiebMasterReductionLean.FockOrder

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fock
open Tilt _root_.Lieb.Affine MeasureTheory Marginal
variable {d n : ℕ}

def prepend (v : Fin d → ℂ) (Y : ArrayM d n) : ArrayM d (n+1) :=
  Matrix.of fun i => Fin.cons (v i) (Y i)

theorem projection_density (v : Fin d → ℂ) (Y : ArrayM d n) :
    star v ⬝ᵥ (Marginal.density Y *ᵥ v) =
      star (star v ᵥ* Y) ⬝ᵥ (omitted (Yᴴ * Y) *ᵥ (star v ᵥ* Y)) := by
  rw [Marginal.density,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,star_vecMul,star_star]

theorem prepend_perm (v : Fin d → ℂ) (Y : ArrayM d n) :
    ((prepend v Y)ᴴ * prepend v Y).permanent =
      (square v : ℂ) * (Yᴴ * Y).permanent + star v ⬝ᵥ (Marginal.density Y *ᵥ v) := by
  let Z := prepend v Y
  have e0 : (Zᴴ * Z) 0 0 = ↑(square v) := by
    rw [Mean.diag]
    simp [Z,prepend]
  have e1 : tailMatrix (Zᴴ * Z) = Yᴴ * Y := by
    ext i j
    simp [Z,prepend,tailMatrix,Matrix.mul_apply,conjTranspose_apply]
  have e2 : (fun i : Fin (n+1) => (Zᴴ * Z) 0 i.succ) = star v ᵥ* Y := by
    funext i
    simp [Z,prepend,vecMul,dotProduct,Matrix.mul_apply,conjTranspose_apply]
  have e3 : (Matrix.of fun i j =>
      ((Zᴴ * Z).submatrix (omitSlot i) (omitSlot j)).permanent) = omitted (Yᴴ * Y) := by
    ext i j
    simp [omitted,← e1,tailMatrix,submatrix_submatrix,Function.comp_def]
    rfl
  rw [perm_exchange (posSemidef_conjTranspose_mul_self Z),e0,e1,e2,e3,projection_density]

/-- Inserting one additional linear form measures exactly the one-slot
density of the other roots, including for a zero or repeated column. -/
theorem proj_integral (v : Fin d → ℂ) (Y : ArrayM d n) :
    Mean (fun z => ‖proj v z‖^2 * roots Y z)
      (square v * (Yᴴ * Y).permanent.re + (star v ⬝ᵥ (Marginal.density Y *ᵥ v)).re) := by
  refine (roots_mean (prepend v Y)).change ?_ ?_
  · intro z
    simp [roots,Fin.prod_univ_succ,prepend]
  simp [prepend_perm,Complex.mul_re]

theorem trace_positive {B C : Square d} (hb : B.PosSemidef) (hc : C.PosSemidef) :
    0 ≤ (B * C).trace.re := by
  obtain ⟨Z,hZ⟩ := gram_factor hb
  rw [← hZ,Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hc.mul_mul_conjTranspose_same Z).trace_nonneg).1

end Fock
end Lieb
