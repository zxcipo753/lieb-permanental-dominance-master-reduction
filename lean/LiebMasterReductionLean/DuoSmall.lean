module

public import LiebMasterReductionLean.DuoPhysical

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

theorem small_site (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (P : Trial d) (he : P.T = Z.total s)
    {x : Index b} (hx : s x ≤ 0.1) :
    P.SiteBound (Z.weight x) (Z.T s x) (B (s x)) := by
  let a := Z.basis x
  let v := a.small (s x)
  have hv := a.small_nn (h.nonneg x)
  have ht : ∑ i, v i < 1 := (a.small_sum (h.nonneg x)).trans_lt (by linarith)
  have hn : 0 < ((Z.cols x)ᴴ * Z.cols x).permanent.re := by
    rw [Z.gram_price]
    exact p_pos hp hu _
  have hm : (P.T - a.matrix v).PosSemidef := by
    rw [he,← Z.T_small hx]
    exact Z.incoming_psd h x
  have hi := Z.small_incoming hp hu h hx
  rw [incoming,← he,Z.T_small hx] at hi
  rw [Z.T_small hx]
  refine ⟨Trial.site a v,P.logSite a v,
    a.replace v (Z.cols x) (Z.gram_diag hu x) hn (Z.frame x) hv ht.le (a.clip_le (h.nonneg x)),
    fun z => (sub_pos.mpr ht).trans_le (Q_lower hv _),
    P.log_site_mean a v hv ht hm,?_⟩
  exact P.small_pair_gain a (h.nonneg x) hx hm hi

theorem gain (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s)
    (hn : ∀ P : Trial d, P.T = Z.total s → ∀ x, 0.1 < s x →
      P.SiteBound (Z.weight x) (Z.T s x) (B (s x))) :
    ∑ x, B (s x) ≤ log (ratio A) := by
  obtain ⟨P,he⟩ := Trial.of_psd (Z.total_psd h)
  rw [← Z.physical]
  refine P.combine (C:=Z.T s) he.symm ?_
  intro x
  rcases le_or_gt (s x) 0.1 with hx|hx
  · exact Z.small_site hp hu h P he hx
  exact hn P he x hx

end Duo.Axes

namespace Duo
open PairScale PairCov Real
variable {b : ℕ} {A : Pack 4 b} {s : Index b → ℝ}

/-- All packet counts are allowed. This criterion includes zero rows
of the balanced weight table and does not require a nonsingular Gram. -/
theorem unsigned_small_balance (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (hs : ∀ i, s i ≤ 0.1) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨d,⟨Z⟩⟩ := axes_exists hp hu
  exact unsigned_of_row hp hu (row_of_balance hp h
    (Z.gain hp hu h fun _ _ i hi => (not_lt.mpr (hs i) hi).elim))

theorem unsigned_of_large_sites
    (h : ∀ (b : ℕ), 5 ≤ b → ∀ (A : Pack 4 b), A.PosSemidef → (∀ r, A r r = 1) →
      ∀ (s : Index b → ℝ), Balanced A s → ∀ (d : ℕ) (Z : Axes A d)
      (P : Trial d), P.T = Z.total s → ∀ x, 0.1 < s x →
      P.SiteBound (Z.weight x) (Z.T s x) (B (s x))) : UnsignedTwoPair := by
  apply unsigned_balanced
  intro b hb A hp hu s hs
  obtain ⟨d,⟨Z⟩⟩ := axes_exists hp hu
  exact Z.gain hp hu hs (h b hb A hp hu s hs d Z)

end Duo
end Lieb
