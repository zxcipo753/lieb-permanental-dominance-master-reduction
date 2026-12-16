module

public import LiebMasterReductionLean.MaximalQuotient

/-!
# Unconditional degree-six reductions

In degree six an intransitive group has a deletable set and an imprimitive
transitive group satisfies the vector bound. A primitive group cannot have
an abelian normal subgroup of positive order other than the identity.
-/
@[expose] public section
noncomputable section
open Equiv Matrix MulAction
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem upper_of_four_set (hi : UpperBelow (Fintype.card I)) {s : Set I} (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) (hl : Nat.card s ≤ 4) :
    Upper H := by
  intro V _ _ _ ρ _ A hp
  rw [Nat.card_eq_fintype_card] at hl
  apply delete_set hi hn hs ρ hp
  exact vector_four_of LiebSolvable.hasPropertyP_S4 hl _ (hp.submatrix _)

theorem upper_six_nonprimitive (hc : Fintype.card I = 6) (hn : ¬ IsPreprimitive H I) :
    Upper H := by
  by_cases ht : IsPretransitive H I
  · intro V _ _ _ ρ _ A hp
    exact (of_vector ρ hp (vector_imprimitive_six hc hn hp)).2
  have hi : UpperBelow (Fintype.card I) := hc.symm ▸ upper_below_six
  have he : ∃ i j : I, j ∉ orbit H i := by
    by_contra! h
    exact ht ⟨fun i j => mem_orbit_iff.mp (h i j)⟩
  obtain ⟨i,j,hj⟩ := he
  by_cases hl : Fintype.card (orbit H i) ≤ 4
  · exact upper_of_four_set hi ⟨i,mem_orbit_self i⟩ (orbit_invariant H i) (by rwa [Nat.card_eq_fintype_card])
  have hs : Fintype.card (↥(orbit H i)ᶜ) ≤ 4 := by
    rw [Fintype.card_compl_set,hc]
    omega
  exact upper_of_four_set hi (s := (orbit H i)ᶜ) ⟨j,hj⟩
    (fun g k => not_congr (orbit_invariant H i g k)) (by rwa [Nat.card_eq_fintype_card])

omit [DecidableEq I] in
theorem six_primitive_radical (hc : Fintype.card I = 6) (ht : IsPreprimitive H I)
    (N : Subgroup H) [N.Normal] (ha : IsMulCommutative N) : N = ⊥ := by
  by_contra hn
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hq : IsQuasiPreprimitive H I := inferInstance
  have := transitive_normal hq N hn
  let i := Classical.arbitrary I
  have he := transitive_abelian_regular N ha i (fun j => exists_smul_eq N i j)
  have hcard : Nat.card N = 6 := (Nat.card_congr (Equiv.ofBijective _ he)).trans
    (Nat.card_eq_fintype_card.trans hc)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G:=N) 3 (by rw [hcard]; decide)
  have hd := orderOf_dvd_of_pow_eq_one (prime_exponent hq N hn ha x)
  rw [hc,hx] at hd
  exact (by decide : ¬ (3 : ℕ) ∣ Nat.minFac 6) hd

theorem upper_six_solvable (hc : Fintype.card I = 6) (hs : Group.IsSolvable H) : Upper H := by
  apply upper_six_nonprimitive hc
  intro ht
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial H := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne I
    obtain ⟨g,hg⟩ := exists_smul_eq H i j
    exact ⟨1,g,fun he => hij (by rw [← hg,← he,one_smul])⟩
  obtain ⟨N,hN,hn,ha⟩ := last_derived hs
  exact hn (six_primitive_radical hc ht N ha)

end Lieb.Reduction
