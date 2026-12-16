module

public import LiebMasterReductionLean.ResolventGaussian

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairAxes.Spectrum
open Real Tilt _root_.Lieb.Affine Fock PairCov PairCov.Trial Axis
variable {d : ℕ} (S : Spectrum d) {X : Columns d}

theorem trace_matrix (v : Fin d → ℝ) : (S.matrix v).trace.re = ∑ i, v i := by
  simpa only [Matrix.mul_one,rotate_one,one_apply_eq,Complex.one_re,mul_one] using
    trace_local S v 1

theorem quadratic (v : Fin d → ℝ) (z : Fin d → ℂ) :
    quad (S.matrix v) z = ∑ i, v i * ‖proj (column S i) z‖^2 := by
  have h := adjoint_form S.U.valᴴ (diagReal v) z
  rw [conjTranspose_conjTranspose,diag_quad] at h
  exact h.symm

def quartic (X : Columns d) (D : Square d) (a : ℝ) : Weight d :=
  fun z => 1 + quad D z + 2*a^2 * normalized X z

theorem site_numerator (v : Fin d → ℝ) {e : ℝ} (he : e = 1 + ∑ i, v i)
    (hp : 0 < e) (z : Fin d → ℂ) :
    e * site S (fun i => e⁻¹*v i) z = 1 + quad (S.matrix v) z := by
  rw [site,Q_eq,diag_quad,← Finset.mul_sum]
  simp_rw [mul_assoc,← Finset.mul_sum]
  have h := adjoint_form S.U.valᴴ (diagReal v) z
  rw [conjTranspose_conjTranspose,diag_quad] at h
  rw [matrix,← h,mul_add,mul_sub,mul_one,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hp.ne']
  linarith

/-- Mix the admissible affine numerator with the unchanged, normalized
two-column weight. This keeps the degree-four part exactly. -/
theorem quartic_below (hu : ∀ i, (Xᴴ*X) i i = 1) (hp : 0 < (Xᴴ*X).permanent.re)
    (hf : S.matrix S.f = F X) (v : Fin d → ℝ) {e : ℝ}
    (he : e = 1 + ∑ i, v i) (hn : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ e*(2*S.f i ^ 2)) (a : ℝ) :
    Below ((e+2*a^2)⁻¹ • quartic X (S.matrix v) a) (normalized X) := by
  have he' : 0 < e := he.symm ▸ add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => hn i)
  have hm : ∑ i, e⁻¹ * v i ≤ 1 := by
    rw [← Finset.mul_sum,inv_mul_le_iff₀ he']
    linarith
  have hr := S.replace (fun i => e⁻¹*v i) X hu hp hf
    (fun i => mul_nonneg (inv_nonneg.mpr he'.le) (hn i)) hm
    (fun i => (inv_mul_le_iff₀ he').mpr (hv i))
  have hd := hr.scale he'.le
  have hl := (Below.refl hr.high).scale (show 0 ≤ 2*a^2 by positivity)
  have hh := (hd.add hl).scale (show 0 ≤ (e+2*a^2)⁻¹ by positivity)
  rw [← add_smul,inv_smul_smul₀ (by positivity : e+2*a^2 ≠ 0)] at hh
  have hq : quartic X (S.matrix v) a =
      e • site S (fun i => e⁻¹*v i) + (2*a^2) • normalized X := by
    funext z
    simp only [quartic,Pi.add_apply,Pi.smul_apply,smul_eq_mul,S.site_numerator v he he']
  rwa [hq]

end PairAxes.Spectrum
end Lieb
