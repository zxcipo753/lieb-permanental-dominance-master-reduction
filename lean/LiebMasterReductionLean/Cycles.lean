module

public import LiebMasterReductionLean.Gains

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {b : ℕ}

theorem three_colours (g : Perm (Fin b)) (s : Finset (Fin b)) (h : ∀ i ∈ s, i ≠ g i) :
    ∃ c : Fin b → Fin 3, ∀ i ∈ s, g i ∈ s → c i ≠ c (g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have pick : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide
    obtain ⟨k,hn,hp⟩ := pick (c (g i)) (c (g.symm i))
    refine ⟨Function.update c i k, ?_⟩
    intro j hj hgj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have he := h _ (Finset.mem_insert_self _ _)
      rw [Function.update_self, Function.update_of_ne he.symm]
      exact hn
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [Function.update_of_ne hji]
    rcases Finset.mem_insert.mp hgj with e|he
    · rw [e, Function.update_self]
      rw [← e, Equiv.symm_apply_apply] at hp
      exact hp.symm
    · rw [Function.update_of_ne (show g j ≠ i from fun e => hi (e ▸ he))]
      exact hc j hj he

theorem log_matching {A : Pack 5 b} (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (g : Perm (Fin b)) (s t : Finset (Fin b)) (hs : ∀ i ∈ s, g i ∉ s)
    (ht : ∀ i ∈ s, i ∈ t ∧ g i ∈ t) :
    ∑ i ∈ s, movingLog A i (g i) ≤ valueLog A t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa using valueLog_nonneg hA hp t
  | @insert i s hi ih =>
    have h0 := Finset.mem_insert_self i s
    have h1 := hs i h0
    have hne : i ≠ g i := fun e => h1 (e ▸ h0)
    have he : ({i,g i} : Finset (Fin b)) ⊆ t := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact (ht _ h0).1
      · exact (ht _ h0).2
    have hle := valueLog_union hA hp (s := {i,g i}) (t := t \ {i,g i}) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset he] at hle
    rw [Finset.sum_insert hi]
    refine (add_le_add (movingLog_le hA hp hne) (ih _ ?_ ?_)).trans hle
    · exact fun j hj hj' => hs j (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hj')
    · intro j hj
      have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
      obtain ⟨ha,hb⟩ := ht j hj'
      have hij : j ≠ i := fun e => hi (e ▸ hj)
      have hji : j ≠ g i := fun e => h1 (e ▸ hj')
      have hgj : g j ≠ i := fun e => hs j hj' (e.symm ▸ h0)
      have hgg : g j ≠ g i := g.injective.ne hij
      simp [ha,hb,hij,hji,hgj,hgg]

/-- The permutation estimate in Section 3. Colour the directed edges
of each moving cycle with three colours. Each colour is a matching,
also when the cycle has length two. -/
theorem quintic_cycle {A : Pack 5 b} (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (g : Perm (Fin b)) :
    (∑ i, Real.log (packetP A i)) +
      (1/3) * (∑ i with i ≠ g i, movingLog A i (g i)) ≤ Real.log A.permanent.re := by
  let s := Finset.univ.filter fun i => i ≠ g i
  obtain ⟨c,hc⟩ := three_colours g s fun i hi => (Finset.mem_filter.mp hi).2
  have he (k : Fin 3) :
      ∑ i ∈ s with c i = k, movingLog A i (g i) ≤ valueLog A Finset.univ := by
    apply log_matching hA hp
    · intro i hi hg
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hg
      exact hc i h1 h3 (h2.trans h4.symm)
    · simp
  have ht := Finset.sum_le_sum (s := Finset.univ) fun k _ => he k
  rw [Finset.sum_fiberwise, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, valueLog, value_univ] at ht
  unfold s at ht
  norm_num at ht
  linarith only [ht]

end Lieb
