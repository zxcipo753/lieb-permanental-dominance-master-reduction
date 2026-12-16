module
public import LiebMasterReductionLean.BlockBase

/-! Tests on induced block actions and on the effective kernel of a pair system.
In particular elements acting only outside the chosen orbit are discarded. -/
@[expose] public section
noncomputable section
open Equiv MulAction Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

structure LocalBaseTests (H : Subgroup (Perm (Fin n))) : Prop where
  regular : ∀ i, RegularNormal (orbitAction H i).range → Fintype.card (orbit H i) ≤ 19
  blocks : ∀ (i : Fin n) (B : Set (orbit H i)), IsBlock (orbitAction H i).range B →
    ∀ k, 0 < k → ∀ a : Fin k → B, DeterminesBlock (orbitAction H i).range B a → B.ncard < 4*k
  pairs : ∀ i b (u : orbit H i ≃ Fin b × Fin 2)
    (p : (orbitAction H i).range →* Perm (Fin b)), 2 ≤ b →
    (∀ g j, (u (g.val j)).1 = p g (u j).1) → IsPreprimitive p.range (Fin b) →
    (¬ alternatingGroup (Fin b) ≤ p.range) → 2^b < Nat.card p.ker ^ 2

theorem local_tests (h : QuarterRestrictions H) : LocalBaseTests H := by
  constructor
  · intro i hr
    obtain ⟨k,a,ha,hk⟩ := regular_base hr
    have hl := h.images i _ a ha
    have hu (m : ℕ) (hm : 5 ≤ m) : 4*(m+1) ≤ 2^m := by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ]; omega
    by_cases hn : 5 ≤ k
    · exact (hl.not_ge ((hu _ hn).trans hk)).elim
    omega
  · intro i B hB k hk a ha
    let : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
    obtain ⟨z,hz⟩ := block_base hB hk ha
    have hc := hB.ncard_block_mul_ncard_orbit_eq (show B.Nonempty from
      ⟨_,(a ⟨0,hk⟩).property⟩)
    rw [Nat.card_eq_fintype_card] at hc
    have he := h.images i _ z hz
    rw [← hc,← mul_assoc] at he
    exact lt_of_mul_lt_mul_right he (Nat.zero_le _)
  intro i b u p hb hp ht ha
  by_contra! hc
  obtain ⟨_,hl,z,he⟩ := pair_base (q := (orbitAction H i).range.subtype) hb hp ht ha hc
  rw [Subgroup.range_subtype] at he
  exact hl.not_gt (h.images i _ z he)

theorem LocalBaseTests.transitive (h : LocalBaseTests H) (hr : PairRestrictions H)
    (ht : TransitiveLetters H) (i : Fin n) {b : ℕ} (hb : 5 ≤ b)
    {u : orbit H i ≃ Fin b × Fin 2} {p : (orbitAction H i).range →* Perm (Fin b)}
    (hp : ∀ g j, (u (g.val j)).1 = p g (u j).1) (hp' : IsPreprimitive p.range (Fin b)) :
    2^b < Nat.card p.ker ^ 2 := by
  apply h.pairs i b u p (by omega) hp hp'
  intro ha
  let r := (orbitAction H i).rangeRestrict
  have he : (p.comp r).range = p.range := by
    apply SetLike.ext
    intro z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨r x,rfl⟩
    rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (orbitAction H i).rangeRestrict_surjective y
    exact ⟨x,rfl⟩
  obtain ⟨j,hj,_⟩ := hr.partner i b u (p.comp r) hb (fun g => hp (r g)) (he.symm ▸ ha)
  exact Set.disjoint_left.mp hj (mem_orbit_iff.mpr (ht i j)) (mem_orbit_self j)

def LocalComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H → OrbitProfile H → BlockRestrictions H →
    PairRestrictions H → QuarterRestrictions H → LocalBaseTests H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A → immanant ρ.character A ≤ A.permanent

theorem residual_iff_local : ResidualComparisons ↔ LocalComparisons := by
  rw [residual_iff_quarter]
  constructor
  · intro h hb m _ K hn hd ho hr hp ha hq hu _
    exact h hb m K hn hd ho hr hp ha hq hu
  intro h hb m _ K hn hd ho hr hp ha hq hu
  exact h hb m K hn hd ho hr hp ha hq hu (local_tests hu)

theorem master_iff_local : EqualBlockReduction ↔ LocalComparisons :=
  equalBlockReduction_iff_residual.trans residual_iff_local

end Lieb.Reduction
