module

public import LiebMasterReductionLean.LevelTopCost

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Net
variable {ι : Type} [Fintype ι] [LinearOrder ι] (G : Net ι) {i j k : ι}
open Barrier

theorem one_cost {S : Finset ι} (hi : i ∉ G.T) (hs : i ∈ S)
    (hl : S.erase i ⊆ G.after i) :
    log (Z G.N S) ≤ G.bill i + log (Z G.N (S.erase i)) := by
  have h := Barrier.singleton G.sym G.nn G.diag (by norm_num : (0:ℝ) ≤ 0.7) (by norm_num)
    (fun k => (G.v_pos k).le) hs (G.v_pos i) (fun j hj =>
      G.hi _ (mt G.mem_T.mpr (G.after_not_top hi (hl hj))))
  rw [← G.share_eq] at h
  have hp := G.v_pos i
  have he : 0.7*(G.share i (S.erase i)*(G.r i * G.v i))/G.v i ≤
      0.49*G.share i (G.after i) := by
    rw [div_le_iff₀ hp]
    have hh : G.share i (S.erase i) ≤ G.share i (G.after i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hl fun j _ _ => G.p_nonneg i j
    have ht := mul_le_mul hh (G.r_cap (mt G.mem_T.mpr hi)) (G.r_pos i).le (G.share_nn i _)
    linarith only [mul_le_mul_of_nonneg_right ht hp.le]
  have hh := h.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl he)
    (Z_pos G.nn _).le)
  have hz := Real.log_le_log (Z_pos G.nn _) hh
  have hb := G.share_nn i (G.after i)
  rw [Real.log_mul (by positivity) (Z_pos G.nn _).ne'] at hz
  exact hz.trans (add_le_add (G.bill_later hi) le_rfl)

theorem later_cost (C : Finset ι) (S : Finset ι)
    (hn : ∀ i ∈ S, i ∉ G.T) (he : ∀ i ∈ S, ∀ j ∈ C, j ∈ G.after i) :
    log (Z G.N (S ∪ C)) ≤ (∑ i ∈ S, G.bill i) + log (Z G.N C) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S G.stamp hs
    have hl : (S ∪ C).erase i ⊆ G.after i := by
      intro j hj
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      rcases Finset.mem_union.mp hj' with h|h
      · exact G.mem_after.mpr ((hm _ h).lt_of_ne (fun e => hne (G.stamp_inj e.symm)))
      exact he _ hi _ h
    have hz : i ∉ C := fun h => (lt_irrefl _) (G.mem_after.mp (he i hi i h))
    have hu : (S ∪ C).erase i = (S.erase i) ∪ C := by
      ext j
      by_cases hh : j = i <;> simp [hh,hz]
    refine (G.one_cost (hn _ hi) (Finset.mem_union_left C hi) hl).trans ?_
    rw [hu,← Finset.add_sum_erase _ _ hi,add_assoc]
    exact add_le_add le_rfl (ih (S.erase i) (Finset.erase_ssubset hi)
      (fun _ h => hn _ (Finset.mem_erase.mp h).2)
      (fun _ h => he _ (Finset.mem_erase.mp h).2))

end Net

end Levels
end Lieb
