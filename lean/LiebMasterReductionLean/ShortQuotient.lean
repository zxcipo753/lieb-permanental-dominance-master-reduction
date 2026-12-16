module
public import LiebMasterReductionLean.PrimeNormals

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

theorem even_regular_power (ht : IsMultiplyPretransitive H I 2)
    {N : Subgroup H} [N.Normal] (i : I) (hi : Function.Bijective fun x : N => x.val.val i)
    (hd : 2 ∣ Nat.card I) : ∃ k : ℕ, Nat.card I = 2^k := by
  rw [← Nat.card_congr (Equiv.ofBijective _ hi)] at hd ⊢
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  apply IsPGroup.iff_card.mp
  intro y
  refine ⟨1,?_⟩
  rw [pow_one]
  by_cases he : y = 1
  · rw [he,one_pow]
  have hne (z : N) (hz : z ≠ 1) : i ≠ z.val.val i := fun h => hz (hi.1 h.symm)
  have hx' : x ≠ 1 := by intro h; rw [h,orderOf_one] at hx; contradiction
  obtain ⟨g,hg,hg'⟩ := is_two_pretransitive_iff.mp ht (hne x hx') (hne y he)
  have hconj : MulAut.conjNormal g x = y := by
    apply hi.1
    change g.val (x.val.val (g.val⁻¹ i)) = y.val.val i
    rw [show g.val⁻¹ i = i from g.val.symm_apply_eq.mpr (Eq.symm hg)]
    exact hg'
  rw [← hconj,← map_pow,← hx,pow_orderOf_eq_one,map_one]

theorem short_quotient_exception {Q : Type} [Group Q] [Finite Q]
    [IsPretransitive H I] (hp : p.Prime) (h5 : 5 ≤ p)
    (f : H →* Q) (hs : Function.Surjective f)
    (hq : ¬ IsCyclic Q) (hd : p ∣ Nat.card Q) (hi : ¬ Function.Injective f)
    (hu : Nat.card I < 2*p) (hr : RegularNormal H → Fintype.card I ≤ 19) :
    p = 7 ∧ Nat.card I = 8 ∧ Nat.card f.ker = 8 ∧
      ∀ i : I, Function.Bijective fun x : f.ker => x.val.val i := by
  have hd' : p ∣ Nat.card H := by
    rw [← Subgroup.card_ker_mul_card_of_surjective hs]
    exact dvd_mul_of_dvd_right hd _
  have ht := long_prime_primitive hp hd' hu
  have hh := H.card_subgroup_dvd_card
  rw [Nat.card_perm] at hh
  have hn := hp.dvd_factorial.mp (hd'.trans hh)
  have he : Nat.card I = p+1 := by
    by_cases h : Nat.card I = p
    · exact (hi (prime_quotient_injective (h.symm ▸ hp) f hs hq)).elim
    by_contra h'
    exact hi (long_prime_quotient ht hp (by omega) hu f hs hq hd)
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  let i := Classical.arbitrary I
  have hk := transitive_normal (H:=H) inferInstance f.ker (mt f.ker_eq_bot_iff.mp hi)
  have hb := free_normal hk (prime_successor_free ht hp he hs hq hd)
  have hm := long_prime_step ht hp (by omega) hu hd'
  have hd₂ : 2 ∣ Nat.card I := by
    obtain ⟨k,hk'⟩ := hp.odd_of_ne_two (by omega)
    omega
  obtain ⟨k,hk'⟩ := even_regular_power (IsMultiplyPreprimitive.isMultiplyPretransitive ..) i (hb i) hd₂
  have hl := hr ⟨f.ker,inferInstance,i,hb i⟩
  rw [← Nat.card_eq_fintype_card] at hl
  have h₁ : 3 ≤ k := by
    by_contra! hh'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)
    omega
  have h₂ : k ≤ 4 := by
    by_contra! hh'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
    omega
  have h₃ : k = 3 := by
    by_contra! hh'
    rw [show k = 4 by omega] at hk'
    rw [show p = 15 by omega] at hp
    exact (by decide : ¬ Nat.Prime 15) hp
  rw [h₃] at hk'
  exact ⟨by omega,hk',(Nat.card_congr (Equiv.ofBijective _ (hb i))).trans hk',hb⟩

end Lieb.Reduction
