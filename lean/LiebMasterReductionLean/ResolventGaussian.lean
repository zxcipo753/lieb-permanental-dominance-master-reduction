module

public import LiebMasterReductionLean.ResolventSupport
public import LiebMasterReductionLean.RadialSite

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
open Set Resolvent
variable {d : ℕ} {x : ℝ}

theorem complex_C (hx : 0 < x) :
    Integrable (fun w : ℂ => log (1+x*‖w‖^2) * Tilt.weight w) ∧
    (∫ w : ℂ, log (1+x*‖w‖^2) * Tilt.weight w) = C x := by
  let g (t : ℝ) := log (1+x*max t 0)
  have hc : Continuous g := by
    unfold g
    fun_prop (disch := intro t; positivity)
  have he : EqOn (fun t => g t * exp (-t)) (logdensity x) (Ioi 0) := by
    intro t ht
    simp only [g,max_eq_left (le_of_lt ht),logdensity]
  have h := radial_law hc ((log_int hx).congr_fun he.symm measurableSet_Ioi)
  rw [setIntegral_congr_fun measurableSet_Ioi he,C_def hx] at h
  simpa only [g,max_eq_left (sq_nonneg _)] using h

variable (P : Trial d) {K : Type} {X : Matrix (Fin d) K ℂ}

def linearTerm (x : ℝ) (X : Matrix (Fin d) K ℂ) (i : K) : Weight d :=
  fun z => 1+x*‖proj (fun k => X k i) z‖^2

theorem linear_pos (hx : 0 < x) (i : K) (z : Fin d → ℂ) :
    0 < linearTerm x X i z := by unfold linearTerm; positivity

theorem linear_mean (hu : ∀ i, (Xᴴ*X) i i = 1) (hx : 0 < x) (i : K) :
    Mean (fun z => log (linearTerm x X i (P.point z))) (C (x*(1+eval P.T X i))) := by
  simp only [linearTerm,proj_point,T,eval_mat]
  obtain ⟨u,hu',he⟩ := tilt_direction (P.unit_dir hu i) P.nn
  have hn := inc_nonneg (P.direction X i) P.nn
  have hl := complex_C (show 0 < x*(1+inc (P.direction X i) P.t) by positivity)
  have hh := projection_law (g := fun w => log (1+x*(1+inc (P.direction X i) P.t)*‖w‖^2)) hu' hl.1
  simp_rw [he,← mul_assoc]
  exact ⟨hh.1,hh.2.trans hl.2⟩

theorem linear_product [Fintype K] (hu : ∀ i, (Xᴴ*X) i i = 1) (hx : 0 < x) :
    Mean (fun z => log ((∏ i, linearTerm x X i) (P.point z)))
      (∑ i, C (x*(1+eval P.T X i))) :=
  P.log_product _ _ (fun i z => linear_pos hx i z) (P.linear_mean hu hx)

end PairCov.Trial
end Lieb
