module

public import LiebMasterReductionLean.TwoStage
public import LiebMasterReductionLean.DuoSmallRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
variable {d : ℕ} {K : Type} [Fintype K] (P : Trial d)

/-- A site of either kind is evaluated at the same covariance. The
definition records the order of replacements in products explicitly. -/
def LocalBound (g : Weight d) (B : Square d) (r : ℝ) : Prop :=
  ∃ (f : Weight d) (m : ℝ), Replacement f g ∧ (∀ z, 0 < f z) ∧
    Mean (fun z => log (f (P.point z))) m ∧ r ≤ m - P.charge B

theorem SiteBound.localBound {P : Trial d} {g : Weight d} {B : Square d} {r : ℝ}
    (h : P.SiteBound g B r) : P.LocalBound g B r := by
  obtain ⟨f,m,hf,hp,hm,hr⟩ := h
  exact ⟨f,m,Replacement.polynomial hf,hp,hm,hr⟩

theorem combined {G : K → Weight d} {C : K → Square d} {r : K → ℝ}
    (hc : ∑ i, C i = P.T) (h : ∀ i, P.LocalBound (G i) (C i) (r i)) :
    ∑ i, r i ≤ log (expected (∏ i, G i)) := by
  choose F m hf hp hl hr using h
  have hb := Replacement.prod Finset.univ hf
  have hu (z) : 0 < (∏ i, F i) z := by
    rw [Finset.prod_apply]
    exact Finset.prod_pos fun i _ => hp i z
  have hv := (P.common_variational hb.low.cont hu hb.low.mean
    (P.log_product F m hp hl)).trans hb.integral
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hr i
  rw [Finset.sum_sub_distrib,P.sum hc] at hs
  exact hs.trans ((le_log_iff_exp_le ((exp_pos _).trans_le hv)).mpr hv)

end PairCov.Trial

namespace Duo.Axes
open Real Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

theorem mixed_gain (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s)
    (hn : ∀ P : Trial d, P.T = Z.total s → ∀ x, 0.1 < s x →
      P.LocalBound (Z.weight x) (Z.T s x) (B (s x))) :
    ∑ x, B (s x) ≤ log (ratio A) := by
  obtain ⟨P,he⟩ := Trial.of_psd (Z.total_psd h)
  rw [← Z.physical]
  refine P.combined (C:=Z.T s) he.symm ?_
  intro x
  rcases le_or_gt (s x) 0.1 with hx|hx
  · exact (Z.small_site hp hu h P he hx).localBound
  exact hn P he x hx

end Duo.Axes
end Lieb
