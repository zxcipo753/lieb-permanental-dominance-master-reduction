module

public import LiebMasterReductionLean.BarrierRevision

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Barrier
open Real Minors
namespace Data
variable {I : Type} [Fintype I] [DecidableEq I] {V N : Matrix I I ℝ}
variable {H : Finset I} {w u : I → ℝ} {μ m : ℝ} (h : Data N H w μ)
include h
theorem update {i : I} (hi : i ∈ H) (hn : ∀ r k, 0 ≤ V r k)
    (hc : ∀ j ∉ H, ∀ k, V j k = (1+N) j k) (hv : V i = (1+N) i) :
    ∃ k ∈ H, V.permanent ≤ (V.updateRow i (revised N H w μ i k)).permanent := by
  obtain ⟨k,hk,hb⟩ := h.select hi hn hc
  let W := V.updateRow i (revised N H w μ i k)
  have he : cofactor W i = cofactor V i :=
    funext fun j => same_cofactor (fun r hr s => by rw [show W r = V r from updateRow_ne hr]) j
  have ht : W i = revised N H w μ i k := updateRow_self
  refine ⟨k,hk,?_⟩
  rw [expand V i,expand W i,hv,he,ht,← Finset.sum_add_sum_compl H,
    ← Finset.sum_add_sum_compl H (fun j => revised N H w μ i k j * cofactor V i j)]
  have hx : ∑ j ∈ Hᶜ, revised N H w μ i k j * cofactor V i j = 0 := by
    exact Finset.sum_eq_zero fun j hj => by
      rw [revised,ite_eq_right (Finset.mem_compl.mp hj),zero_mul]
  have hy : ∑ j ∈ H, revised N H w μ i k j * cofactor V i j =
      (∑ j ∈ H, (1+N) i j*cofactor V i j) + exitCost N H w μ i*cofactor V i k := by
    refine (Finset.sum_congr rfl (g:=fun j => ((1+N) i j+
      if j = k then exitCost N H w μ i else 0)*cofactor V i j)
        (fun j hj => by rw [revised,ite_eq_left hj])).trans ?_
    simp [add_mul,ite_mul,Finset.sum_add_distrib,hk]
  rw [hx,add_zero,hy,exitCost,Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  have he' := Finset.mem_compl.mp hj
  rw [Matrix.add_apply,Matrix.one_apply,ite_eq_right (show i ≠ j from fun a => he' (a ▸ hi)),zero_add]
  exact hb _ he'

theorem iterate (s : Finset I) (hs : s ⊆ H) :
    ∃ V : Matrix I I ℝ, (1+N).permanent ≤ V.permanent ∧ (∀ i j, 0 ≤ V i j) ∧
      (∀ i ∉ s, V i = (1+N) i) ∧ (∀ i ∈ s, ∃ k ∈ H, V i = revised N H w μ i k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1+N,le_rfl,Minors.nonnegative h.nn,fun _ _ => rfl,by simp⟩
  | @insert i s hi ih =>
    have hl := Finset.insert_subset_iff.mp hs
    obtain ⟨V,hv,hn,he,hr⟩ := ih hl.2
    have hc (j) (hj : j ∉ H) (k) : V j k = (1+N) j k := by rw [he j (mt (@hl.2 j) hj)]
    obtain ⟨k,hk,hv'⟩ := h.update hl.1 hn hc (he i hi)
    refine ⟨V.updateRow i (revised N H w μ i k),hv.trans hv',?_,?_,?_⟩
    · intro r j
      by_cases e : r = i
      · rw [e,updateRow_self]
        exact h.revised_nn i k j
      rw [updateRow_ne e]
      exact hn r j
    · intro r hh
      simp only [Finset.mem_insert,not_or] at hh
      rw [updateRow_ne hh.1,he _ hh.2]
    intro r hh
    by_cases e : r = i
    · exact ⟨k,hk,by rw [e,updateRow_self]⟩
    rw [updateRow_ne e]
    exact hr r ((Finset.mem_insert.mp hh).resolve_left e)

end Data

end Barrier
end Lieb
