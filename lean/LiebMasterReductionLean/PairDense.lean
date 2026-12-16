module

public import LiebMasterReductionLean.PairVariance

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem of_log (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Data A L)
    (hc : ∑ i, (log (L i i) + price (radius (edges L) i)) ≤ log A.permanent.re) :
    L.permanent ≤ A.permanent.re := by
  have hx := Finset.prod_pos (s:=Finset.univ) fun i _ => pos h i
  have hy := Finset.prod_pos (s:=Finset.univ) (f:=fun i => √(1+radius (edges L) i ^ 2))
    (fun _ _ => by positivity)
  refine (price_product h).trans ?_
  apply (Real.log_le_log_iff (mul_pos hx hy) (Balance.unit_positive hp hu)).mp
  rw [Real.log_mul hx.ne' hy.ne', Real.log_prod (fun i _ => (pos h i).ne'),
    Real.log_prod (fun _ _ => by positivity)]
  simp_rw [Real.log_sqrt (by positivity : 0 ≤ 1+radius (edges L) _ ^ 2)]
  rw [Finset.sum_add_distrib] at hc
  exact hc

theorem dense (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Data A L)
    (hs : ∀ i, 0.8 ≤ signal (edges L) i) : L.permanent ≤ A.permanent.re := by
  refine of_log hp hu h (le_trans (Finset.sum_le_sum fun i _ => ?_) (log_gain hp hu h))
  obtain ⟨hr,he,hf⟩ := radius_bounds (edges_nn h.nn) (edge_le h) i
  exact add_le_add le_rfl (dense_cost (scale_lo h i) (scale_hi h i) hr he hf (hs i))

theorem dihedral_dense (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hs : ∀ i, 0.8 ≤ signal (edges (table A)) i) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  exact ⟨h₁,h₂,h₃,(cast_mono ((bigger A).trans (dense hp hu (table_data hp hu) hs))).trans
    (real_cast (permanent_nonneg hp)).le⟩

end Discount
end Lieb
