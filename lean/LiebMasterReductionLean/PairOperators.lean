module

public import LiebMasterReductionLean.PairSpectrum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairAxes
open Real
variable {d : ℕ}

open Axis
def F (V : Columns d) : Square d :=
  ((√(2 * (Vᴴ * V).permanent.re) : ℂ)⁻¹) • (V * Vᴴ)

theorem spectrum (V : Columns d) (hu : ∀ i, (Vᴴ * V) i i = 1) :
    ∃ a : Spectrum d, a.matrix a.f = F V := by
  have hv := posSemidef_conjTranspose_mul_self V
  have ht := Pairs.unit_energy hv hu
  have hn : 0 < 2*(Vᴴ * V).permanent.re := by
    rw [← ht]
    simp [Pairs.energy,hu]
    positivity
  refine spectrum_of_rank ?_ ?_ ?_
  · apply (posSemidef_self_mul_conjTranspose V).smul
    exact inv_nonneg.mpr (cast_mono (sqrt_nonneg _))
  · rw [F,← Matrix.mul_smul]
    exact (Matrix.rank_mul_le_left _ _).trans (V.rank_le_card_width.trans (by simp))
  have he : ((V * Vᴴ) * (V * Vᴴ)).trace.re = 2*(Vᴴ * V).permanent.re := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc Vᴴ V Vᴴ,
      Matrix.mul_assoc (Vᴴ * V) Vᴴ V,Five.trace_norms hv.isHermitian]
    exact ht
  rw [F,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,← Complex.ofReal_pow,
    Real.sq_sqrt hn.le,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he,inv_mul_cancel₀ hn.ne']

theorem overlap (U V : Columns d) :
    ((F U)*(F V)).trace.re =
      Pairs.energy (Uᴴ * V) / (√(2*(Uᴴ * U).permanent.re)*√(2*(Vᴴ * V).permanent.re)) := by
  have he : (U * Uᴴ * (V * Vᴴ)).trace.re = Pairs.energy (Uᴴ * V) := by
    rw [Pairs.energy,← trace_norm]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [F,F,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,
    Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he,
    div_eq_inv_mul]

end PairAxes
end Lieb
