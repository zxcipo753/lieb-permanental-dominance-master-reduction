module

public import LiebMasterReductionLean.TwoAxisFrame
public import LiebMasterReductionLean.TransitionParallel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)


open Trial
variable {x : Index b}

theorem a_large {s : ℝ} (hs : 0.74 ≤ s) : 1 ≤ k s*(1+s)/2 := by
  have hm := k_mono (show (0:ℝ) ≤ 0.74 by norm_num) hs
  rw [k_third (by norm_num) (by norm_num)] at hm
  nlinarith

theorem radial_bound (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (P : Trial d) (he : P.T = Z.total s) (hx : 0.1 < s x)
    {t : ℝ} (ht : 2*L A x ≤ t) (hg : t^2 ≤ Z.signalSq (Z.total s) x)
    (hb : B (s x) ≤ Transition.radial (L A x) (k (s x)) t) :
    P.LocalBound (Z.weight x) (Z.T s x) (B (s x)) := by
  have hn : 0 < ((Z.cols x)ᴴ * Z.cols x).permanent.re := by
    rw [Z.gram_price]; exact p_pos hp hu _
  obtain ⟨hl,hL⟩ := L_range hp hu x
  have hk := k_pos (show 0 < s x by linarith)
  have hc : 0 < L A x := by linarith
  rw [Z.T_large hx]
  refine P.radial_site (Z.gram_diag hu x) hn (by positivity) ?_
  rw [he,Z.gram_price]
  exact hb.trans (Transition.radial_sum hl hL hk.le (k_le _) (L_price hp hu x)
    (Z.increment_pos hp hu h hx) ht hg)

theorem high_site (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (P : Trial d) (he : P.T = Z.total s) (hx : 0.74 ≤ s x)
    (ht : s x ≤ 0.86) (hl : 1.24 ≤ L A x) :
    P.LocalBound (Z.weight x) (Z.T s x) (B (s x)) := by
  have hh := (L_range hp hu x).2
  have hr := Transition.high hl hh hx ht
  refine Z.radial_bound hp hu h P he (by linarith : 0.1 < s x) ?_ ?_ hr
  · linarith only [hh,a_large hx]
  rw [show L A x+k (s x)*(1+s x) = L A x+k (s x)+k (s x)*s x by ring]
  exact Z.signal_mid hp hu h (by linarith) (by linarith)

theorem regular_site (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (P : Trial d) (he : P.T = Z.total s) (hx : 0.1 < s x)
    (ht : s x < 0.86) (hf : Z.regular s x) :
    P.LocalBound (Z.weight x) (Z.T s x) (B (s x)) := by
  obtain ⟨hl,hh⟩ := L_range hp hu x
  have hm := (Z.basis x).column_mass (X:=Z.cols x) (Z.gram_diag hu x) (Z.normal_eq x)
  have hr := Transition.regular_good hl hh hx.le ht.le (fun hs hg =>
    (Z.basis x).regular_large hf (a_large hs) hm hl hg)
  rcases hr with hr|⟨hr,hL⟩
  · exact Z.product_good hp hu h P he hx ht hf hr
  exact Z.high_site hp hu h P he hr ht.le hL

end Duo.Axes

namespace Duo
open PairScale PairCov Real
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}

theorem unsigned_regular (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (Z : Axes A d)
    (hs : ∀ x, 0.1 < s x → s x < 0.86 → Z.regular s x ∨ (0.74 ≤ s x ∧ 1.24 ≤ Axes.L A x)) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  apply unsigned_of_row hp hu
  apply row_of_balance hp h
  refine Z.gain_of_transition hp hu h ?_
  intro P he x hx ht
  rcases hs x hx ht with hf|⟨hf,hl⟩
  · exact Z.regular_site hp hu h P he hx ht hf
  exact Z.high_site hp hu h P he hf ht.le hl

theorem unsigned_of_corrected
    (h : ∀ (b : ℕ), 5 ≤ b → ∀ (A : Pack 4 b), A.PosSemidef → (∀ r, A r r = 1) →
      ∀ (s : Index b → ℝ), Balanced A s → ∀ (d : ℕ) (Z : Axes A d)
      (P : Trial d), P.T = Z.total s → ∀ x, 0.1 < s x → s x < 0.86 →
      ¬ Z.regular s x → (0.74 ≤ s x → Axes.L A x < 1.24) →
      P.LocalBound (Z.weight x) (Z.T s x) (B (s x))) : UnsignedTwoPair := by
  apply unsigned_of_transition
  intro b hb A hp hu s hs d Z P he x hx ht
  by_cases hf : Z.regular s x
  · exact Z.regular_site hp hu hs P he hx ht hf
  by_cases hr : 0.74 ≤ s x ∧ 1.24 ≤ Axes.L A x
  · exact Z.high_site hp hu hs P he hr.1 ht.le hr.2
  exact h b hb A hp hu s hs d Z P he x hx ht hf (fun hv => lt_of_not_ge fun hl => hr ⟨hv,hl⟩)

end Duo
end Lieb
