module

public import LiebMasterReductionLean.PairBalance

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def interactions (A : Pack 4 b) : Table b := Matrix.of (psi A)

abbrev Balanced (A : Pack 4 b) (s : Index b → ℝ) :=
  PairScale.Balanced (interactions A) s

theorem interactions_symm (hp : A.PosSemidef) : (interactions A).IsSymm :=
  Matrix.IsSymm.ext (psi_symm hp)

theorem has_parameters (hp : A.PosSemidef) : ∃ s : Index b → ℝ, Balanced A s :=
  PairScale.exists_balance (psi_nn A) (interactions_symm hp)

theorem balanced_radius (hp : A.PosSemidef) {s : Index b → ℝ} (hs : Balanced A s) :
    ∃ u : Index b → ℝ, (∀ i, 0 < u i) ∧ ∀ i, q A u i = PairScale.phi (s i) :=
  hs.scales (psi_nn A) (interactions_symm hp)

theorem row_of_balance (hp : A.PosSemidef) {s : Index b → ℝ} (hs : Balanced A s)
    (he : ∑ i, PairScale.B (s i) ≤ log (ratio A)) : RowEstimate A := by
  obtain ⟨u,hu,h⟩ := balanced_radius hp hs
  refine ⟨u,hu,?_⟩
  simp_rw [h]
  exact he

def BalancedGain : Prop :=
  ∀ b : ℕ, 5 ≤ b → ∀ A : Pack 4 b, A.PosSemidef → (∀ r, A r r = 1) →
    ∀ s : Index b → ℝ, Balanced A s → ∑ i, PairScale.B (s i) ≤ log (ratio A)

theorem unsigned_balanced (h : BalancedGain) : UnsignedTwoPair := by
  apply unsigned_of_d7
  intro b hb A hp hu
  obtain ⟨s,hs⟩ := has_parameters hp
  exact row_of_balance hp hs (h b hb A hp hu s hs)

end Duo
end Lieb
