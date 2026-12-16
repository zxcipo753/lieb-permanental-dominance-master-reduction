module

public import LiebMasterReductionLean.AllBlocks
public import LiebMasterReductionLean.Wreath
public import LiebMasterReductionLean.SingularWitness
public import LiebMasterReductionLean.HookAlternating
public import LiebMasterReductionLean.ResidualWitness

/-!
# Remaining cases of the equal-block reduction

The equivalence below isolates what is still needed for the converse.
It uses the original definitions of both dominance and signed blocks.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical ComplexOrder Pointwise
namespace Lieb.Reduction

variable {n : ℕ}

/-- Transitivity on the given set of letters. -/
def TransitiveLetters (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ i j : Fin n, ∃ g : H, g.val i = j

/-- Necessary conditions on a least intransitive failure. -/
structure CoupledOrbits (H : Subgroup (Perm (Fin n))) : Prop where
  intransitive : ¬ TransitiveLetters H
  size : 14 ≤ n
  prime : ∀ i : Fin n, (Nat.card (orbit H i)).Prime →
    ∃ j : Fin n, Disjoint (orbit H i) (orbit H j) ∧ Fintype.card (orbit H i) ≤ Fintype.card (orbit H j)
  five : ∀ i : Fin n, Fintype.card (orbit H i) = 5 →
    ∃ j : Fin n, Disjoint (orbit H i) (orbit H j) ∧ 9 ≤ Fintype.card (orbit H j) ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict
  maximal : ∀ i, (∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range) →
    7 ≤ Fintype.card (orbit H i) ∧
    (IsMulCommutative (commutator (orbitAction H i).range) ∨ ProperNoncyclic (orbitAction H i).range) ∧
    (NoCommutingNormals (orbitAction H i).range →
      ∃ N : Subgroup (orbitAction H i).range, N.Normal ∧ N ≠ ⊥ ∧
        6 * Nat.card N ≤ Nat.card (orbitAction H i).range)
  images : ∀ i : Fin n, 5 ≤ Fintype.card (orbit H i) ∧
    ¬ IsMulCommutative (orbitAction H i).range
  largest : ∃ i : Fin n, ¬ IsSimpleGroup (orbitAction H i).range ∧
    ∀ j, Fintype.card (orbitAction H j).range ≤ Fintype.card (orbitAction H i).range
  distinct : ∀ i j, Disjoint (orbit H i) (orbit H j) →
    (orbitAction H i).ker ≠ (orbitAction H j).ker
  coupled : ∀ i, (orbit H i)ᶜ.Nonempty →
    ∃ g : H, ∀ k : H, (∀ j ∉ orbit H i, k.val j = j) → orbitAction H i k ≠ orbitAction H i g

theorem Minimal.cases_fin [NeZero n] {H : Subgroup (Perm (Fin n))} (h : Minimal H)
    (hb : SignedBlocks) : (TransitiveLetters H ∧ ¬ IsMulCommutative H) ∨ CoupledOrbits H := by
  by_cases ht : TransitiveLetters H
  · exact Or.inl ⟨ht,h.nonabelian⟩
  obtain ⟨_,hi,hm⟩ := (h.orbit_alternative hb).resolve_left ht
  have hc (i : Fin n) : (orbit H i)ᶜ.Nonempty := by
    by_contra hn
    have hall (j : Fin n) : j ∈ orbit H i := by
      by_contra he
      exact hn ⟨j,he⟩
    exact ht (fun j k => mem_orbit_iff.mp (mem_orbit_trans (hall k) (mem_orbit_symm.mp (hall j))))
  obtain ⟨k,hk₀,hk⟩ := hm
  have hn := h.coupled_fourteen hb k (hc k) hk
  rw [Fintype.card_fin] at hn
  refine Or.inr ⟨ht,hn,fun i => h.prime_companion i (hc i),fun i => h.five_partner hb i (hc i),
    fun i hmax => ⟨h.maximal_degree hb i (hc i) hmax,h.maximal_quotient hb i (hc i) hmax,
      h.maximal_normal_bound hb i (hc i) hmax⟩,
    fun i => ⟨h.profile.size i,(hi i).2⟩,⟨k,hk₀,hk⟩,?_,?_⟩
  · intro i j hd
    exact h.distinct_kernels hb ⟨i,mem_orbit_self i⟩ hd
      (orbit_invariant H i) (orbit_invariant H j)
  · intro i hc
    exact h.proper_support ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i)

/-- Both remaining cases retain the induction hypotheses on degree and order. -/
def RemainingCases : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    ((TransitiveLetters H ∧ ¬ IsMulCommutative H) ∨ CoupledOrbits H) → Upper H

theorem sufficiency_of_cases (hs : RemainingCases) : SignedBlocks → Dominance := by
  intro hb
  apply induction_principle
  intro J _ _ _ N hm
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  have hd := hH.degree
  rw [Fintype.card_fin] at hd
  exact hH.failure (hs hb _ H hH.degree_ge_six hd (fun _ hk => hH.order hk) (hH.cases_fin hb))

theorem equalBlockReduction_iff_cases : EqualBlockReduction ↔ RemainingCases := by
  constructor
  · intro h hb n _ H _ _ _ _ V _ _ _ ρ hi A hp
    exact (h.mpr hb _ H V ρ hi A hp).2
  · exact fun hs => ⟨necessity,sufficiency_of_cases hs⟩

theorem Minimal.small_transitive [NeZero n] {H : Subgroup (Perm (Fin n))}
    (h : Minimal H) (ht : TransitiveLetters H) (hn : n < 10) :
    IsPreprimitive H (Fin n) := by
  let : IsPretransitive H (Fin n) := ⟨ht⟩
  constructor
  intro B hB
  by_contra hnt
  obtain ⟨ha,hb,hm⟩ := block_bounds hB hnt
  rw [Fintype.card_fin] at hm
  have h1 := Nat.mul_le_mul_left B.ncard hb
  have h2 := Nat.mul_le_mul_right (orbit H B).ncard ha
  apply h.failure
  intro V _ _ _ ρ _ A hp
  exact (of_vector ρ hp (vector_packets LiebSolvable.hasPropertyP_S4 hB hnt
    (by omega) (by omega) hp)).2

/-- The remaining transitive comparisons separate the natural giants
from the other actions. The faithful giant characters exclude the
standard character, its sign twist and every full hook restriction. -/
def ResidualAction (H : Subgroup (Perm (Fin n))) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) : Prop :=
  (TransitiveLetters H ∧ (n < 10 → IsPreprimitive H (Fin n)) ∧
    (n = 6 → ¬ Group.IsSolvable H) ∧
    (n < 14 → ¬ IsPreprimitive H (Fin n) → n = 10 ∨ n = 12) ∧
    (∀ k (b : Fin k → Fin n), Determines H b → 3*n < 16*k) ∧
    (alternatingGroup (Fin n) ≤ H → Function.Injective ρ ∧ ¬ IsStandard H ρ.character) ∧
    (alternatingGroup (Fin n) ≤ H → ∀ k, k < n → ¬ ∀ g : H, ρ.character g = Hook.character k g.val)) ∨
    CoupledOrbits H

/-- Only degrees at least six remain. The comparison is tested on one
orbit-diagonal correlation matrix satisfying all the witness conditions. -/
def ResidualComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H →
    OrbitProfile H → BlockRestrictions H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A → immanant ρ.character A ≤ A.permanent

theorem Minimal.eliminate [NeZero n] {H : Subgroup (Perm (Fin n))} (h : Minimal H)
    (hb : SignedBlocks) (hs : ResidualComparisons) : False := by
  have hd := h.degree
  rw [Fintype.card_fin] at hd
  have hn := h.degree_ge_six
  apply h.failure
  intro V _ _ _ ρ hi A hp
  by_contra hx
  obtain ⟨B,hw,hf⟩ := h.witness hi hp hx
  have hp' := hw.psd
  apply hf
  refine hs hb _ _ hn hd (fun _ hk => h.order hk) (h.restrictions hb) h.profile h.all_blocks V ρ hi
    (fun N _ => Inertia.homogeneous N h hi hp' hf)
    (fun N _ ha i ht => h.kills_translations N ha i ht hi hp' hf)
    (Crossing.vanishing hi hp' hf) ?_ B hw
  rcases h.cases_fin hb with ⟨ht,_⟩|hc
  · refine Or.inl ⟨ht,h.small_transitive ht,?_,?_,?_,?_,?_⟩
    · exact fun he hsv => h.failure (upper_six_solvable ((Fintype.card_fin _).trans he) hsv)
    · intro hs hp
      simpa only [Fintype.card_fin] using h.transitive_cutoff ht (by simpa using hs) hp
    · intro k b hd
      simpa only [Fintype.card_fin] using h.large_base ht hd
    · intro ha
      exact ⟨giant_faithful (by omega) ha (no_commuting_giant (by omega) ha hi hp' hf),
        fun hx => hf (standard_giant (by omega) ha hx hp')⟩
    · intro ha k hk he
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact hf (Hook.giant ha hi hp' (by simpa using hk) he)
  exact Or.inr hc

theorem sufficiency_of_residual (hs : ResidualComparisons) : SignedBlocks → Dominance := by
  intro hb
  apply induction_principle
  intro J _ _ _ N hm
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  exact hH.eliminate hb hs

theorem equalBlockReduction_iff_residual : EqualBlockReduction ↔ ResidualComparisons := by
  constructor
  · intro h hb n _ H _ _ _ _ _ _ V _ _ _ ρ hi _ _ _ _ A hw
    exact (h.mpr hb _ H V ρ hi A hw.psd).2
  · exact fun hs => ⟨necessity,sufficiency_of_residual hs⟩

end Lieb.Reduction

