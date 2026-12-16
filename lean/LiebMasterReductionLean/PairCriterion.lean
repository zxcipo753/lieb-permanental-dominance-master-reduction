module

public import LiebMasterReductionLean.AxisWeights

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def ratio (A : Pack 4 b) := A.permanent.re / ∏ x, p A x

theorem log_ratio (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) : log (ratio A) = budget A := by
  have hn := Finset.prod_pos (s:=Finset.univ) fun i _ => p_pos hp hu i
  rw [ratio,physical_formula hp hu,mul_div_cancel_left₀ _ hn.ne',Real.log_exp]

/-- Formula (d7). The radius q uses the weights psi from (d4), including
the smaller of the two axis coefficients on every pair of vertices. -/
def RowEstimate (A : Pack 4 b) : Prop :=
  ∃ k : Index b → ℝ, (∀ x, 0 < k x) ∧
    ∑ x, log (1 + q A k x ^ 2) / 2 ≤ log (ratio A)

theorem cost_of_row (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (hc : RowEstimate A) :
    ∃ k : Index b → ℝ, (∀ x, 0 < k x) ∧ cost A k ≤ budget A := by
  obtain ⟨k,hk,he⟩ := hc
  rw [log_ratio hp hu] at he
  refine ⟨fun x => √(k x),fun x => sqrt_pos.mpr (hk x),le_trans ?_ he⟩
  refine Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add le_rfl ?_)) (by norm_num)
  exact pow_le_pow_left₀ (radius_nn _ _ _) (comparison hp hu hk x) _

theorem unsigned_of_row (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (hc : RowEstimate A) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨k,hk,he⟩ := cost_of_row hp hu hc
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  exact ⟨h₁,h₂,h₃,(cast_mono (of_cost hp hu hk he)).trans (real_cast (permanent_nonneg hp)).le⟩

end Duo

theorem unsigned_of_d7
    (h : ∀ b : ℕ, 5 ≤ b → ∀ A : Pack 4 b, A.PosSemidef → (∀ r, A r r = 1) →
      Duo.RowEstimate A) : UnsignedTwoPair :=
  Duo.of_pair_cost fun b hb A hp hu => Duo.cost_of_row hp hu (h b hb A hp hu)

end Lieb
