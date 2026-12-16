module

public import LiebMasterReductionLean.TrialLists

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
variable {d a b : ℕ}

abbrev Metric (d : ℕ) := {D : Square d // D.PosDef}

theorem reciprocal_nn (X : Lists d a b) (i j : Fin b) : 0 ≤ reciprocal X i j :=
  (maxPD_nonneg _).trans (pd_reciprocal X i j)

theorem factor_inf (X : Lists d a b) (i j : Fin b) {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ D, t ≤ metricTrial X i j D * c) : t ≤ reciprocal X i j * c := by
  rcases hc.eq_or_lt with he|he
  · subst c
    simpa using h ⟨1,PosDef.one⟩
  exact (div_le_iff₀ he).mp (le_reciprocal X i j (fun D => (div_le_iff₀ he).mpr (h D)))

theorem product_inf (X : Lists d a b) (σ : Perm (Fin b)) (s : Finset (Fin b))
    {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ D : Fin b → Metric d, t ≤ (∏ i ∈ s, metricTrial X i (σ i) (D i)) * c) :
    t ≤ (∏ i ∈ s, reciprocal X i (σ i)) * c := by
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using h (fun _ => ⟨1,PosDef.one⟩)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,mul_assoc]
    apply factor_inf _ _ _ (mul_nonneg (Finset.prod_nonneg (fun _ _ => reciprocal_nn _ _ _)) hc)
    intro E
    rw [mul_left_comm]
    refine ih (mul_nonneg (Real.sqrt_nonneg _) hc) (fun D => ?_)
    have he := h (Function.update D i E)
    rw [Finset.prod_insert hi,Function.update_self,mul_assoc,mul_left_comm] at he
    have hh : (∏ j ∈ s, metricTrial X j (σ j) (Function.update D i E j)) =
        ∏ j ∈ s, metricTrial X j (σ j) (D j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from ne_of_mem_of_not_mem hj hi)]
    rwa [hh] at he

end Transfer
end Lieb
