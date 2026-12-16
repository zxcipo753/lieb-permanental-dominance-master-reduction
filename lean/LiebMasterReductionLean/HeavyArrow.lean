module

public import LiebMasterReductionLean.TopTransfer

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Motion
open Transfer
variable {b a d : ℕ}

theorem product_le_one {w : Fin b → ℝ} (hn : ∀ i, 0 ≤ w i) (he : ∀ i, w i ≤ 1)
    (s : Finset (Fin b)) : ∏ i ∈ s, w i ≤ 1 := by
  simpa using Finset.prod_le_prod₀ (s:=s) (fun i _ => hn i) (fun i _ => he i)

theorem product_shrink {w : Fin b → ℝ} (hn : ∀ i, 0 ≤ w i) (he : ∀ i, w i ≤ 1)
    {s t : Finset (Fin b)} (hst : t ⊆ s) : ∏ i ∈ s, w i ≤ ∏ i ∈ t, w i := by
  rw [← Finset.prod_sdiff hst]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => hn i) (product_le_one hn he _)

/-- The heaviest arrow blocks at most its own position, its successor and
its predecessor. Charge two of the discarded weights to this edge. -/
theorem pick (g : Perm (Fin b)) {s : Finset (Fin b)} {k : ℕ} (hs : 3*k+2 ≤ s.card)
    {w : Fin b → ℝ} (hn : ∀ i, 0 ≤ w i) (he : ∀ i, w i ≤ 1) :
    ∃ i ∈ s, ∃ r ⊆ s, 3*k ≤ r.card+1 ∧
      (∀ j ∈ r, j ∉ ({i,g i} : Finset (Fin b)) ∧ g j ∉ ({i,g i} : Finset (Fin b))) ∧
      ∏ j ∈ s, w j ≤ w i^2 * ∏ j ∈ r, w j := by
  obtain ⟨i,hi,hm⟩ := s.exists_max_image w (Finset.card_pos.mp (by omega))
  let u : Finset (Fin b) := {i,g i,g⁻¹ i}
  have hc : u.card ≤ 3 := by
    have ht := Finset.card_insert_le i ({g i,g⁻¹ i} : Finset (Fin b))
    have hw := Finset.card_insert_le (g i) ({g⁻¹ i} : Finset (Fin b))
    rw [Finset.card_singleton] at hw
    exact ht.trans (by omega)
  have hx : 3*k-1 ≤ (s \ u).card := le_trans (by omega : 3*k-1 ≤ s.card-u.card)
    (Finset.le_card_sdiff u s)
  obtain ⟨r,hr,hd⟩ := Finset.exists_subset_card_eq hx
  have hr' : r ⊆ s := hr.trans Finset.sdiff_subset
  have ho (j) (hj : j ∈ r) : j ∉ u := (Finset.mem_sdiff.mp (hr hj)).2
  have hi' : i ∉ r := fun e => ho i e (by simp [u])
  refine ⟨i,hi,r,hr',by omega,?_,?_⟩
  · intro j hj
    have ht := ho j hj
    simp only [u,Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    have ha : g j ≠ i := fun e => ht.2.2 (by rw [← e]; simp)
    simp [ht.1,ht.2.1,ha]
  have hsize : (insert i r).card < s.card := by rw [Finset.card_insert_of_notMem hi']; omega
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  have hh : insert j (insert i r) ⊆ s := Finset.insert_subset hj (Finset.insert_subset hi hr')
  refine (product_shrink hn he hh).trans ?_
  rw [Finset.prod_insert hj',Finset.prod_insert hi',← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm j hj) (hn i))
    (Finset.prod_nonneg fun t _ => hn t)

end Motion
end Lieb
