module
public import LiebMasterReductionLean.SmallSplit

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical Pointwise ComplexOrder
namespace Lieb.Reduction
variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

structure PrimeRestrictions (H : Subgroup (Perm (Fin n))) : Prop where
  pairs : TransitiveLetters H → ¬ IsPreprimitive H (Fin n) →
    ∀ p : ℕ, 5 ≤ p → p.Prime → n = 2*p → PrimePairAction H p ∧ ¬ FullOrderTwo p
  fourteen : n = 14 → ¬ IsPreprimitive H (Fin n) → SevenPairAction H
  split : ¬ TransitiveLetters H → n ≤ 16 →
    (n = 15 ∧ ∃ i j, SevenEight H i j) ∨
    (n = 16 ∧ ∃ i j : Fin n, (orbit H i)ᶜ = orbit H j ∧
      Fintype.card (orbit H i) = 8 ∧ Fintype.card (orbit H j) = 8)
  small : ∀ i, (orbit H i)ᶜ.Nonempty → Fintype.card (orbit H i) ≤ 6 →
    ∃ j : Fin n, Disjoint (orbit H i) (orbit H j) ∧ 12 ≤ Fintype.card (orbit H j) ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict
  large : ∀ i, (orbit H i)ᶜ.Nonempty → (Nat.card (orbit H i)).Prime → 8 < Nat.card (orbit H i) →
    ∃ j : Fin n, Disjoint (orbit H i) (orbit H j) ∧
      2 * Nat.card (orbit H i) < Fintype.card (orbit H j) ∧
      ¬ (Nat.card (orbit H j)).Prime ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict ∧
        ¬ Function.Injective q

theorem Minimal.prime_restrictions [NeZero n] (h : Minimal H) (hb : SignedBlocks) :
    PrimeRestrictions H := by
  refine ⟨?_,?_,h.small_split hb,h.small_partner hb,h.prime_partner hb⟩
  · intro ht hn p h5 hp he
    have hc := (Fintype.card_fin n).trans he
    exact ⟨h.double_prime_action hb ht hc h5 hp hn,
      fun hf => hn (h.primitive_full_order hb ht hc h5 hp hf)⟩
  intro he hn
  have ht := h.transitive_below_fifteen hb (by simp [he])
  exact (h.double_prime_action hb ht (b:=7) (by simp [he]) (by decide) (by decide) hn).seven
def PrimeComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H → OrbitProfile H → BlockRestrictions H →
    PairRestrictions H → QuarterRestrictions H → LocalBaseTests H → JointTests H → PrimeRestrictions H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A → immanant ρ.character A ≤ A.permanent

theorem Minimal.eliminate_prime [NeZero n] {H : Subgroup (Perm (Fin n))} (h : Minimal H)
    (hb : SignedBlocks) (hs : PrimeComparisons) : False := by
  have hd := h.degree
  rw [Fintype.card_fin] at hd
  have hn := h.degree_ge_six
  apply h.failure
  intro V _ _ _ ρ hi A hp
  by_contra hx
  obtain ⟨B,hw,hf⟩ := h.witness hi hp hx
  have hp' := hw.psd
  apply hf
  refine hs hb _ _ hn hd (fun _ hk => h.order hk) (h.restrictions hb) h.profile h.all_blocks
    (h.pair_restrictions hb) (h.quarter_restrictions hb) (local_tests (h.quarter_restrictions hb))
    hw.joint (h.prime_restrictions hb) V ρ hi
    (fun N _ => Inertia.homogeneous N h hi hp' hf)
    (fun N _ ha i ht => h.kills_translations N ha i ht hi hp' hf)
    (Crossing.vanishing hi hp' hf) ?_ B hw
  rcases h.cases_fin hb with ⟨ht,_⟩|hc
  · refine Or.inl ⟨ht,h.small_transitive ht,?_,?_,?_,?_,?_⟩
    · exact fun he hsv => h.failure (upper_six_solvable ((Fintype.card_fin _).trans he) hsv)
    · intro hs hp
      exact Or.inr ((h.pair_restrictions hb).small ht hs hp).1
    · intro k b hd
      simpa only [Fintype.card_fin] using h.large_base ht hd
    · intro ha
      exact ⟨giant_faithful (by omega) ha (no_commuting_giant (by omega) ha hi hp' hf),
        fun hx => hf (standard_giant (by omega) ha hx hp')⟩
    · intro ha k hk he
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact hf (Hook.giant ha hi hp' (by simpa using hk) he)
  exact Or.inr hc


theorem joint_iff_prime : JointComparisons ↔ PrimeComparisons := by
  constructor
  · intro h hb n _ H hn hd ho hr hp ha hq hu hl hj _
    exact h hb n H hn hd ho hr hp ha hq hu hl hj
  intro h
  apply master_iff_joint.mp
  refine ⟨necessity,?_⟩
  intro hb
  apply induction_principle
  intro J _ _ _ N hm
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  exact hH.eliminate_prime hb h

theorem residual_iff_prime : ResidualComparisons ↔ PrimeComparisons :=
  residual_iff_joint.trans joint_iff_prime

/-- The reduction is unconditional. Proving the right-hand side remains open here. -/
theorem master_iff_prime : EqualBlockReduction ↔ PrimeComparisons :=
  master_iff_joint.trans joint_iff_prime

end Lieb.Reduction
