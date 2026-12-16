module

public import LiebMasterReductionLean.MotionBudget

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Motion
open Transfer
variable {b a d : ℕ}

variable {X : Lists d a b}

local notation "P" => packetP (Xᴴ * X)

theorem selected (ha : 1 ≤ a) (hp : ∀ i, 0 < P i) (g : Perm (Fin b))
    {s t : Finset (Fin b)} {k : ℕ} (hs : 3*k ≤ s.card+1)
    (hm : ∀ i ∈ s, i ≠ g i) (ht : ∀ i ∈ s, i ∈ t ∧ g i ∈ t) :
    (∏ i ∈ t, P i) * (1 + budget a k * ∏ i ∈ s, W X i (g i)) ≤ packetValue (Xᴴ * X) t := by
  have hA := posSemidef_conjTranspose_mul_self X
  have hn (i) := nonneg X i (g i)
  have he (i) := upper hp i (g i)
  induction k generalizing s t with
  | zero => simpa [budget] using value_product hA t
  | succ k ih =>
    obtain ⟨i,hi,r,hr,hc,ho,hx⟩ := pick g (by omega : 3*k+2 ≤ s.card) hn he
    let u : Finset (Fin b) := {i,g i}
    have hu : u ⊆ t := by
      unfold u
      rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ht i hi
    have hr' : ∀ j ∈ r, j ∈ t \ u ∧ g j ∈ t \ u := by
      intro j hj
      obtain ⟨ha,hb⟩ := ht j (hr hj)
      exact ⟨Finset.mem_sdiff.mpr ⟨ha,(ho j hj).1⟩,Finset.mem_sdiff.mpr ⟨hb,(ho j hj).2⟩⟩
    have hy := ih hc (fun j hj => hm j (hr hj)) hr'
    have hb := pair ha hp i (g i) (hm i hi)
    have hn' : 0 ≤ (∏ j ∈ r, W X j (g j)) := Finset.prod_nonneg fun j _ => hn j
    have hz := mul_le_mul hb hy (mul_nonneg (Finset.prod_nonneg fun j _ => (hp j).le)
      (add_nonneg zero_le_one (mul_nonneg (budget_nonneg _ _) hn'))) (value_nonneg hA _)
    have hd : Disjoint u (t \ u) := Finset.disjoint_sdiff
    have hh := hz.trans (value_union hA hd)
    rw [mul_mul_mul_comm,← Finset.prod_union hd,Finset.union_sdiff_of_subset hu] at hh
    exact (mul_le_mul_of_nonneg_left (budget_step k (sq_nonneg _)
      (pow_le_one₀ (hn i) (he i)) hn' (product_le_one hn he r) hx)
      (Finset.prod_nonneg fun j _ => (hp j).le)).trans hh

theorem moving (ha : 1 ≤ a) (hp : ∀ i, 0 < P i) (g : Perm (Fin b)) {k : ℕ}
    (h : 3*k ≤ g.supportFinset.card+1) :
    (∏ i, P i) + budget a k * contribution X g ≤ (Xᴴ * X).permanent.re := by
  have hh := selected ha hp g h (fun i hi => (Perm.mem_supportFinset_iff.mp hi).symm)
    (t:=Finset.univ) (fun _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
  have he : ∏ i ∈ g.supportFinset, W X i (g i) = ∏ i, W X i (g i) := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [not_not.mp (mt Perm.mem_supportFinset_iff.mpr hi),unit hp]
  rw [he,value_univ] at hh
  rw [scaled_term hp]
  linarith only [hh]

end Motion
end Lieb
