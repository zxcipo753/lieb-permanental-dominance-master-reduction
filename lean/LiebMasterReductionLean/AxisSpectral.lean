module

public import LiebMasterReductionLean.DuoReduction
public import LiebMasterReductionLean.FiveSpectral
public import LiebMasterReductionLean.PairTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Axis
open Real Pairs
variable {d b : ℕ}
abbrev Columns (d : ℕ) := Matrix (Fin d) (Fin 2) ℂ

theorem spectral_cap {M : Square d} (hm : M.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) (he : (M * M).trace.re ≤ r^2) :
    ((r:ℂ) • (1 : Square d) - M).PosSemidef := by
  let U := hm.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Square d) U
  let D := diagonal (fun i => (hm.eigenvalues i : ℂ))
  have hd : M = C D := hm.spectral_theorem
  have hb (i) : hm.eigenvalues i ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [Five.trace_square hm] at he
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (hm.eigenvalues j))
      (Finset.mem_univ i)).trans he
  have hp : ((r:ℂ) • (1 : Square d) - D).PosSemidef := by
    have h : (r:ℂ) • (1 : Square d) - D =
        diagonal (fun i => ((r-hm.eigenvalues i : ℝ):ℂ)) := by
      ext i j
      by_cases e : i = j <;> simp [D,e]
    rw [h]
    exact posSemidef_diagonal_iff.mpr fun i => cast_mono (sub_nonneg.mpr (hb i))
  have hh : (C ((r:ℂ) • (1 : Square d) - D)).PosSemidef :=
    hp.mul_mul_conjTranspose_same U.val
  rwa [map_sub,map_smul,map_one,← hd] at hh

theorem columns_cap (V : Columns d) (hu : ∀ i, (Vᴴ * V) i i = 1) :
    ((√(2*(Vᴴ * V).permanent.re):ℂ) • (1 : Square d) - V * Vᴴ).PosSemidef := by
  have hv := posSemidef_conjTranspose_mul_self V
  have hp := (Complex.nonneg_iff.mp (permanent_nonneg hv)).1
  apply spectral_cap (posSemidef_self_mul_conjTranspose V).isHermitian (sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc Vᴴ V Vᴴ,Matrix.mul_assoc (Vᴴ * V) Vᴴ V,Five.trace_norms hv.isHermitian]
  exact (unit_energy hv hu).le

theorem cross_cap (U V : Columns d) (hu : ∀ i, (Vᴴ * V) i i = 1) :
    ((√(2*(Vᴴ * V).permanent.re):ℂ) • (Uᴴ * U) - (Uᴴ * V) * (Uᴴ * V)ᴴ).PosSemidef := by
  have h := (columns_cap V hu).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul] at h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using h

end Axis
end Lieb
