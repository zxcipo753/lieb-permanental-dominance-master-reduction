module

public import LiebMasterReductionLean.DuoProduct
public import LiebMasterReductionLean.UnsignedFour

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def cost (A : Pack 4 b) (k : Index b → ℝ) := ∑ x, log (1+radius A k x ^ 2)/2

theorem product_exp (A : Pack 4 b) (k : Index b → ℝ) :
    ∏ x, √(1+radius A k x^2) = exp (cost A k) := by
  rw [cost,exp_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Real.log_sqrt (by positivity),Real.exp_log (by positivity)]

theorem of_cost (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) (hc : cost A k ≤ budget A) :
    (prices A pairAbs).permanent ≤ A.permanent.re := by
  apply of_discounted hp hu hk
  apply le_of_sq_le_sq _ (exp_pos _).le
  refine (product hp hu hk).trans ?_
  rw [product_exp,sq,← exp_add,add_halves]
  exact exp_le_exp.mpr hc

/-- The matching discount uses the exact permanent of the four roots on
each edge. This permits any lower bound on that edge ratio. -/
def PairCost : Prop :=
  ∀ b : ℕ, 5 ≤ b → ∀ A : Pack 4 b, A.PosSemidef → (∀ r, A r r = 1) →
    ∃ k : Index b → ℝ, (∀ x, 0 < k x) ∧ cost A k ≤ budget A

theorem of_pair_cost (hc : PairCost) : UnsignedTwoPair := by
  intro b hb A hp
  rcases lt_or_ge b 5 with hl|hl
  · exact unsigned_through_four hb (by omega) hp
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  refine ⟨h₁,h₂,h₃,?_⟩
  obtain ⟨B,w,hB,hu,hw,he⟩ := normalize_all hp
  obtain ⟨k,hk,hk'⟩ := hc b hl B hB hu
  refine (cast_mono (packet_price_transfer he ?_ (of_cost hB hu hk hk'))).trans
    (real_cast (permanent_nonneg hp)).le
  intro i j
  simp only [prices,of_apply,Pairs.scale_price he hw]
  ring

end Duo
end Lieb
