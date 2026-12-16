module

public import LiebMasterReductionLean.HookExchange

/-!
# Dominance for every hook of the symmetric group

The scaled hook sum at level k is the sum of all bordered products on
that level. In a bordered product with distinct indices the border can
be moved to the determinant side. This gives the nonnegative exchange
term on the next level and proves the hook recurrence.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Hook

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {k : ℕ}

theorem incidence_mark (f : Finset I → I → ℂ) (k : ℕ) :
    ∑ s ∈ univ.powersetCard k, ∑ i ∈ sᶜ, f (insert i s) i =
      ∑ s ∈ univ.powersetCard (k+1), ∑ i ∈ s, f s i := by
  have h (i : I) :
      ∑ s ∈ univ.powersetCard k, (if i ∉ s then f (insert i s) i else 0) =
      ∑ t ∈ univ.powersetCard (k+1), (if i ∈ t then f t i else 0) := by
    rw [← sum_filter,← sum_filter]
    refine sum_bij (fun s _ => insert i s) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      obtain ⟨hs,hi⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_insert_of_notMem hi,(mem_powersetCard.mp hs).2]⟩,mem_insert_self ..⟩
    · intro s hs t ht he
      have hh := congrArg (fun u : Finset I => u.erase i) he
      simpa [(mem_filter.mp hs).2,(mem_filter.mp ht).2] using hh
    · intro t ht
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      exact ⟨t.erase i,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem hi,(mem_powersetCard.mp ht).2,Nat.add_sub_cancel]⟩,
        notMem_erase _ _⟩,insert_erase hi⟩
  have hc (s : Finset I) : sᶜ = univ.filter (· ∉ s) := by ext; simp
  simp_rw [hc,sum_filter]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]


theorem pivot_self (A : Matrix I I ℂ) {s : Finset I} {i : I} (hi : i ∈ sᶜ) :
    pivot A s i i = value A (insert i s) := by
  have he : (insert i s)ᶜ = (sᶜ : Finset I).erase i := by ext; simp
  rw [pivot,border_self A (mem_compl.mp hi),cross_diag,value,he]

def total (A : Matrix I I ℂ) (k : ℕ) :=
  ∑ s ∈ univ.powersetCard k, ∑ i ∈ sᶜ, ∑ j ∈ sᶜ, pivot A s i j

theorem pivot_step (A : Matrix I I ℂ) (k : ℕ) :
    total A k =
      ∑ s ∈ univ.powersetCard (k+1), ((s.card:ℂ) * value A s + charge A s) := by
  let f (s : Finset I) (j : I) :=
    value A s + ∑ i ∈ sᶜ, pivot A (s.erase j) i j
  refine Eq.trans (b := ∑ s ∈ univ.powersetCard k, ∑ j ∈ sᶜ, f (insert j s) j)
    (sum_congr rfl fun s _ => ?_) ?_
  · rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_sum_erase _ _ hj,pivot_self A hj]
    have he : (insert j s)ᶜ = (sᶜ : Finset I).erase j := by ext; simp
    simp only [f,he,erase_insert (mem_compl.mp hj)]
  rw [incidence_mark]
  refine sum_congr rfl fun s _ => ?_
  simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,charge_eq]

theorem card_split (s : Finset I) : (s.card:ℂ) + ↑(sᶜ : Finset I).card = ↑(Fintype.card I) := by
  rw [← Nat.cast_add,card_add_card_compl]

theorem total_step (A : Matrix I I ℂ) (k : ℕ) :
    total A k + total A (k+1) =
      (Fintype.card I:ℂ) * ∑ g, exterior (k+1) g * term A g := by
  rw [pivot_step,exterior_sum,total,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [add_assoc,charge_add,← add_mul,card_split]

theorem charge_empty (A : Matrix I I ℂ) : charge A ∅ = 0 := by simp [charge_eq]

theorem total_eq (A : Matrix I I ℂ) (k : ℕ) :
    total A k = (Fintype.card I:ℂ) * ∑ g, character k g * term A g := by
  induction k with
  | zero =>
    simp only [character,exterior_sum,total,powersetCard_zero,sum_singleton]
    simpa [charge_empty] using charge_add A ∅
  | succ k ih =>
    simp only [character,sub_mul,sum_sub_distrib,mul_sub,← ih,← total_step,add_sub_cancel_left]

theorem degree_formula (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) :
    (Fintype.card I : ℂ) * character k (1 : Perm I) =
      ∑ s ∈ (univ : Finset I).powersetCard k, (↑(sᶜ : Finset I).card : ℂ) := by
  induction k with
  | zero => simp [character,exterior_one]
  | succ k ih =>
    have hi := incidence (I := I) (fun _ => 1) k
    simp only [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_univ] at hi
    simp only [character,exterior_one,mul_sub,ih,hi]
    rw [← sub_mul]
    simp only [card_compl]
    by_cases h : k+1 ≤ Fintype.card I
    · refine Eq.trans (b := ∑ _s ∈ (univ : Finset I).powersetCard (k+1), ((Fintype.card I:ℂ) - ↑(k+1:ℕ))) ?_ (sum_congr rfl (fun s hs => ?_))
      · rw [sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_comm]
      · rw [(mem_powersetCard.mp hs).2,Nat.cast_sub h]
    have he : (univ : Finset I).powersetCard (k+1) = ∅ :=
      powersetCard_eq_empty.mpr (by simpa using lt_of_not_ge h)
    rw [he,sum_empty,Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,mul_zero]

theorem all_upper [Nonempty I] (hp : A.PosSemidef) (k : ℕ) :
    ∑ g, character k g * term A g ≤ character k (1 : Perm I) * A.permanent := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℂ) < Fintype.card I)).mp
  rw [← total_eq,← mul_assoc,degree_formula,sum_mul,total]
  refine sum_le_sum fun s _ => ?_
  exact (le_add_of_nonneg_left (charge_nonneg hp s)).trans
    ((charge_add A s).trans_le (mul_le_mul_of_nonneg_left (value_le hp s) (Nat.cast_nonneg _)))

theorem all_symmetric [Nonempty I] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (⊤ : Subgroup (Perm I)) V} (hi : ρ.IsIrreducible)
    (hp : A.PosSemidef)
    (hc : ∀ g, ρ.character g = character k g.val) :
    immanant ρ.character A ≤ A.permanent := by
  rw [immanant,inv_mul_le_iff₀ (Inertia.degree_pos ρ hi)]
  simp_rw [hc]
  exact (Equiv.sum_comp Subgroup.topEquiv.toEquiv (fun g => character k g * term A g)).trans_le
    (all_upper hp k)

end Lieb.Reduction.Hook
