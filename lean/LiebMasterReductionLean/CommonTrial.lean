module

public import LiebMasterReductionLean.PairReplacement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
variable {d : ℕ} {K : Type} [Fintype K] (P : Trial d)

def result (f : Weight d) := expected (fun z => log (f (P.point z)))

theorem common_variational {f : Weight d} (hc : Continuous f) (hp : ∀ z, 0 < f z)
    (hi : Mean f (expected f)) {m : ℝ} (hl : Mean (fun z => log (f (P.point z))) m) :
    exp (m - ∑ k, (P.t k - log (1+P.t k))) ≤ expected f := by
  have h := rotation hi hc P.U.val P.U.property.1
  have hu : Continuous (fun z => P.U.val *ᵥ z) :=
    P.U.val.mulVecLin.continuous_of_finiteDimensional
  have t := variational (f:=fun z => f (P.U.val *ᵥ z)) P.nn (hc.comp hu)
    (fun _ => hp _) h.integrable hl.integrable
  rw [← hl.value,← h.value]
  exact t

theorem log_product (F : K → Weight d) (m : K → ℝ)
    (hp : ∀ i z, 0 < F i z)
    (hl : ∀ i, Mean (fun z => log (F i (P.point z))) (m i)) :
    Mean (fun z => log ((∏ i, F i) (P.point z))) (∑ i, m i) := by
  refine (Mean.sum hl).change ?_ rfl
  intro z
  rw [Finset.prod_apply,Real.log_prod (fun i _ => (hp i _).ne')]

/-- A local choice of a positive factor, tested against all products of
squared linear forms, measured at the common covariance. -/
def SiteBound (g : Weight d) (B : Square d) (r : ℝ) : Prop :=
  ∃ (f : Weight d) (m : ℝ), Below f g ∧ (∀ z, 0 < f z) ∧
    Mean (fun z => log (f (P.point z))) m ∧ r ≤ m - P.charge B

theorem combine {G : K → Weight d} {C : K → Square d} {r : K → ℝ}
    (hc : ∑ i, C i = P.T) (h : ∀ i, P.SiteBound (G i) (C i) (r i)) :
    ∑ i, r i ≤ log (expected (∏ i, G i)) := by
  choose F m hf hp hl hr using h
  have hb := Below.prod Finset.univ (F:=F) (G:=G) fun i _ => hf i
  have hu (z) : 0 < (∏ i, F i) z := by
    rw [Finset.prod_apply]
    exact Finset.prod_pos fun i _ => hp i z
  have hv := (P.common_variational hb.low.continuous hu hb.low.mean
    (P.log_product F m hp hl)).trans hb.integral
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hr i
  rw [Finset.sum_sub_distrib,P.sum hc] at hs
  exact hs.trans ((le_log_iff_exp_le ((exp_pos _).trans_le hv)).mpr hv)

theorem log_site_mean (a : Spectrum d) (b : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∑ i, b i < 1)
    (hp : (P.T - a.matrix b).PosSemidef) :
    Mean (fun z => log (site a b (P.point z))) (P.logSite a b) := by
  obtain ⟨N,hn⟩ := gram_factor (P.extra_psd a b hp)
  have he : Nᴴ * Nᴴᴴ = P.extra a b := by rwa [conjTranspose_conjTranspose]
  exact ⟨(P.affine_transfer a b hb ht _ he).integrable,rfl⟩

end PairCov.Trial
end Lieb
