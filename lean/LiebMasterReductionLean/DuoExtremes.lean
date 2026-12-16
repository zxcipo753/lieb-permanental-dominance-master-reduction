module

public import LiebMasterReductionLean.RadialGlobal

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

theorem increment_pos (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (hx : 0.1 < s x) (i : Fin 2) :
    0 < eval (Z.total s) (Z.cols x) i := by
  have h₁ : 0 ≤ Z.received s x i := Finset.sum_nonneg fun j _ => Z.load_nn hp hu h x j i
  have h₂ := Z.received_eq hp hu hx i
  have h₃ := k_pos (show 0 < s x by linarith)
  have h₄ := (L_range hp hu x).1
  exact pos_of_mul_pos_right (show 0 < L A x * eval (Z.total s) (Z.cols x) i by linarith)
    (by linarith)

/-- In the large regime both roots can be regularized individually.
All other pairs use the very same trial, including clipped small senders. -/
theorem radial_large (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (P : Trial d) (he : P.T = Z.total s) (hx : 0.86 ≤ s x) :
    P.LocalBound (Z.weight x) (Z.T s x) (B (s x)) := by
  have hx' : 0.1 < s x := by linarith
  have ht := k_large (show 0.85 ≤ s x by linarith)
  obtain ⟨hl,hu'⟩ := L_range hp hu x
  have hn : 0 < ((Z.cols x)ᴴ * Z.cols x).permanent.re := by
    rw [Z.gram_price]
    exact p_pos hp hu _
  rw [Z.T_large hx',ht]
  refine P.radial_site (Z.gram_diag hu x) hn (by linarith) ?_
  rw [he,Z.gram_price]
  have hv := Z.increment_pos hp hu h hx'
  rcases le_total (s x) 14 with h₁|h₁
  · have hg := Z.signal_mid hp hu h hx' h₁
    rw [ht,show L A x + 1.7 + 1.7 * s x = Radial.signal (L A x) (s x)
      by unfold Radial.signal; ring] at hg
    exact Radial.mid hl hu' hx h₁ (L_price hp hu x) hv hg
  have hg := Z.signal_tail hp hu h h₁
  rw [ht] at hg
  exact Radial.tail hl hu' h₁ (L_price hp hu x) (fun i => (hv i).le) hg

theorem gain_of_transition (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s)
    (hn : ∀ P : Trial d, P.T = Z.total s → ∀ x, 0.1 < s x → s x < 0.86 →
      P.LocalBound (Z.weight x) (Z.T s x) (B (s x))) :
    ∑ x, B (s x) ≤ log (ratio A) := by
  refine Z.mixed_gain hp hu h ?_
  intro P he x hx
  rcases lt_or_ge (s x) 0.86 with ht|ht
  · exact hn P he x hx ht
  exact Z.radial_large hp hu h P he ht

end Duo.Axes

namespace Duo
open PairScale PairCov Real
variable {b : ℕ} {A : Pack 4 b} {s : Index b → ℝ}

theorem unsigned_extremes (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (hs : ∀ i, s i ≤ 0.1 ∨ 0.86 ≤ s i) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨d,⟨Z⟩⟩ := axes_exists hp hu
  apply unsigned_of_row hp hu
  apply row_of_balance hp h
  refine Z.gain_of_transition hp hu h ?_
  intro _ _ i hi ht
  exact (ht.not_ge ((hs i).resolve_left hi.not_ge)).elim

theorem unsigned_of_transition
    (h : ∀ (b : ℕ), 5 ≤ b → ∀ (A : Pack 4 b), A.PosSemidef → (∀ r, A r r = 1) →
      ∀ (s : Index b → ℝ), Balanced A s → ∀ (d : ℕ) (Z : Axes A d)
      (P : Trial d), P.T = Z.total s → ∀ x, 0.1 < s x → s x < 0.86 →
      P.LocalBound (Z.weight x) (Z.T s x) (B (s x))) : UnsignedTwoPair := by
  apply unsigned_balanced
  intro b hb A hp hu s hs
  obtain ⟨d,⟨Z⟩⟩ := axes_exists hp hu
  exact Z.gain_of_transition hp hu hs (h b hb A hp hu s hs d Z)

end Duo
end Lieb
