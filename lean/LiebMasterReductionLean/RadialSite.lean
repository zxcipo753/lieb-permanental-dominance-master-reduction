module

public import LiebMasterReductionLean.TrialEvaluation

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
open Panels
variable {d n : ℕ} (P : Trial d) {X : Marginal.ArrayM d n}

def radialTerm (X : Marginal.ArrayM d n) (i : Fin (n+1)) : Weight d :=
  fun z => Tilt.U (eval P.T X i) (‖proj (fun k => X k i) z‖^2)

theorem radial_mean (hu : ∀ i, (Xᴴ*X) i i = 1) (i : Fin (n+1)) :
    Mean (fun z => log (P.radialTerm X i (P.point z))) (phi (eval P.T X i)) := by
  simp only [radialTerm,proj_point,T,eval_mat]
  have he := expected_log_dilated (P.unit_dir hu i) P.nn
  exact ⟨he.1,he.2⟩

theorem radial_product (hu : ∀ i, (Xᴴ*X) i i = 1) :
    RadialOrder (∏ i, P.radialTerm X i) (roots X) := by
  let g (i : Fin (n+1)) : Weight d := fun z => ‖proj (fun k => X k i) z‖^2
  have he : roots X = ∏ i, g i := by ext; simp [roots,g]
  rw [he]
  exact RadialOrder.prod _ fun i _ => RadialOrder.regularize (gram_unit hu i) (P.eval_nn X i)

/-- A radial choice for an entire packet. No positive definiteness
assumption is imposed on the matrix of columns. -/
theorem radial_site (hu : ∀ i, (Xᴴ*X) i i = 1) (hp : 0 < (Xᴴ*X).permanent.re)
    {r c : ℝ} (hr : 0 ≤ r)
    (hb : c ≤ (∑ i, (phi (eval P.T X i) - r * J (eval P.T X i))) -
      log (Xᴴ*X).permanent.re) :
    P.LocalBound (normalized X) ((r:ℂ) • (X*Xᴴ)) c := by
  let p := (Xᴴ*X).permanent.re
  let f := ∏ i, P.radialTerm X i
  have hn (i z) : 0 < P.radialTerm X i z := U_pos (P.eval_nn X i) _
  have hf (z) : 0 < f z := by
    unfold f
    rw [Finset.prod_apply]
    exact Finset.prod_pos fun i _ => hn i z
  have ht := (P.radial_product hu).scale (inv_nonneg.mpr hp.le)
  refine ⟨p⁻¹ • f,(∑ i, phi (eval P.T X i)) - log p,
    Replacement.radial ht (Cone.scale (inv_nonneg.mpr hp.le) (Cone.atom X)),
    fun z => mul_pos (inv_pos.mpr hp) (hf z),?_,?_⟩
  · refine ((P.log_product _ _ hn (P.radial_mean hu)).sub (Mean.const _)).change ?_ rfl
    intro z
    rw [Pi.smul_apply,smul_eq_mul,Real.log_mul (inv_ne_zero hp.ne') (hf _).ne',Real.log_inv]
    change log (f _) - log p = _
    ring
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hb
  unfold p
  linarith only [hb,P.charge_le hu hr]

end PairCov.Trial
end Lieb
