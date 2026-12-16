module

public import LiebMasterReductionLean.TwelvePairs

/-! Motion and parity in a primitive nongiant action on six pairs. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction
variable {T : Subgroup (Perm (Fin 6))}

theorem six_motion (ht : IsPreprimitive T (Fin 6)) (ha : ¬ alternatingGroup (Fin 6) ≤ T)
    {g : Perm (Fin 6)} (hg : g ∈ T) (hne : g ≠ 1) : 4 ≤ g.supportFinset.card := by
  have := Perm.two_le_card_supportFinset_of_ne_one hne
  by_contra! h
  apply ha
  rcases (by omega : g.supportFinset.card = 2 ∨ g.supportFinset.card = 3) with h2|h3
  · rw [Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem ht g
      (Perm.card_supportFinset_eq_two.mp h2) hg]
    exact le_top
  exact Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem ht
    (card_supportFinset_eq_three_iff.mp h3) hg

theorem six_even_at_fixed (ht : IsPreprimitive T (Fin 6)) (ha : ¬ alternatingGroup (Fin 6) ≤ T)
    {g : Perm (Fin 6)} (hg : g ∈ T) (hpow : g ^ 10 = 1)
    {i : Fin 6} (hi : g i = i) : Perm.sign g = 1 := by
  have he : (g ^ 5) ^ 2 = 1 := by rw [← pow_mul]; exact hpow
  have hs : Perm.sign (g ^ 5) = Perm.sign g := by
    rw [map_pow]
    rcases Int.units_eq_one_or (Perm.sign g) with h|h <;> rw [h] <;> decide
  rw [← hs]
  by_cases h : g ^ 5 = 1
  · rw [h,map_one]
  have hl := six_motion ht ha (T.pow_mem hg 5) h
  have hfix : (g ^ 5) i = i := by
    have hm : ∀ k : ℕ, (g ^ k) i = i := by
      intro k
      induction k with
      | zero => simp
      | succ k hk => rw [pow_succ,Perm.mul_apply,hi,hk]
    exact hm 5
  have hp := Finset.card_lt_card (show (g ^ 5).supportFinset ⊂ Finset.univ from
    ⟨Finset.subset_univ _,fun h => by simpa [hfix] using h (Finset.mem_univ i)⟩)
  rw [Finset.card_univ,Fintype.card_fin] at hp
  rw [Perm.sign_of_pow_two_eq_one he,Perm.card_fixedPoints,Perm.sum_cycleType,Fintype.card_fin,
    show (6 - (6 - (g ^ 5).supportFinset.card)) / 2 = 2 by omega]
  decide

theorem six_even_order (he : T ≤ alternatingGroup (Fin 6)) : Nat.card T ≠ 120 := by
  intro ho
  let A := alternatingGroup (Fin 6)
  let S := T.subgroupOf A
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; decide)
  have hs : Nat.card S = 120 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe he).toEquiv).trans ho
  have ha : Nat.card A = 360 := by unfold A; rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  have hi := S.card_mul_index
  rw [hs,ha] at hi
  rcases Subgroup.Normal.eq_bot_or_eq_top S.normalCore with h|h
  · have hh := S.index_normalCore_le_factorial_index
    rw [h,Subgroup.index_bot,ha,show S.index = 3 by omega] at hh
    exact (by decide : ¬360 ≤ Nat.factorial 3) hh
  have ht : S = ⊤ := top_unique (h ▸ S.normalCore_le)
  rw [ht,Subgroup.card_top,ha] at hs
  contradiction

end Lieb.Reduction
