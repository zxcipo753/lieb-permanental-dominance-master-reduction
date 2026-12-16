module

public import LiebMasterReductionLean.LowStrip

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def few (u : Fin d → ℝ) :=
  (Finset.univ.filter (fun i => u i ≠ 0)).card ≤ 4

theorem few_sum {u : Fin d → ℝ} (hf : few u) (hc : ∀ i, u i ≤ 1/4) :
    (∑ i, u i) ≤ 1 ∧ ∀ i, u i ≠ 0 → (∑ j, u j) ≤ u i + 3/4 := by
  let s := Finset.univ.filter (fun i => u i ≠ 0)
  have he : ∑ i, u i = ∑ i ∈ s, u i :=
    (Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hu => by
      by_contra hh
      exact hu (Finset.mem_filter.mpr ⟨hi,hh⟩))).symm
  have hb (t : Finset (Fin d)) : ∑ i ∈ t, u i ≤ (t.card : ℝ)/4 := by
    refine (Finset.sum_le_sum (s:=t) fun i _ => hc i).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul];ring
  rw [he]
  have hs : s.card ≤ 4 := hf
  have hh : (s.card : ℝ) ≤ 4 := by exact_mod_cast hs
  refine ⟨(hb s).trans (by linarith),?_⟩
  intro i hi
  have hm : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  have ha : ((s.erase i).card : ℝ) ≤ 3 := by
    norm_cast
    rw [Finset.card_erase_of_mem hm]; omega
  rw [← Finset.add_sum_erase s u hm]
  exact add_le_add le_rfl ((hb _).trans (by linarith))

structure Capped (M : Square d) : Prop where
  psd : M.PosSemidef
  bound : (ceiling d - M).PosSemidef
  trace : M.trace.re ≤ 1
  lower : ∀ v, 0 < quad M v → M.trace.re - 3/4 ≤ loss M v
  upper : ∀ v, 0 < quad M v → loss M v ≤ 1/4

theorem capped_trial (P : Trial d) (hf : few P.t) (hc : ∀ i, P.t i ≤ 1/4) :
    Capped P.T := by
  have hp : P.T.PosSemidef := mat_psd P P.nn
  obtain ⟨he,hs⟩ := few_sum hf hc
  have hh (v : Fin d → ℂ) : square (P.T *ᵥ v) =
      ∑ i, P.t i * P.t i * ‖(P.U.valᴴ *ᵥ v) i‖ ^ 2 := by
    rw [square_mul hp,Trial.T,product_mat,quad_mat]
  refine ⟨hp,?_,(real_trace P).le.trans he,?_,?_⟩
  · rw [← mat_ceiling P,Trial.T,mat_sub]
    exact mat_psd P fun i => sub_nonneg.mpr (hc i)
  · intro v hv
    rw [loss,le_div_iff₀ hv,hh,real_trace,Trial.T,quad_mat,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : P.t i = 0
    · simp only [h,zero_mul,mul_zero,le_refl]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hs i h]) (P.nn i)) (sq_nonneg _)
  intro v hv
  rw [loss,div_le_iff₀ hv,hh,Trial.T,quad_mat,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc (1/4 : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc i) (P.nn i)) (sq_nonneg _)

end Low
end Lieb
