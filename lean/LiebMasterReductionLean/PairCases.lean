module

public import LiebMasterReductionLean.PairCutoff

/-! The residual comparison can be restricted to actions satisfying the
pair tests, including when an orbit is coupled to other orbits. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical ComplexOrder Pointwise
namespace Lieb.Reduction
variable {n : ℕ}

structure PairRestrictions (H : Subgroup (Perm (Fin n))) : Prop where
  small : TransitiveLetters H → n < 14 → ¬ IsPreprimitive H (Fin n) → n = 12 ∧ SixPairCover H
  six : n = 6 → IsPreprimitive H (Fin n) → ¬ alternatingGroup (Fin n) ≤ H →
    Nat.card H = 60 ∨ Nat.card H = 120
  linked : ∀ i j, Disjoint (orbit H i) (orbit H j) →
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (p : H →* Perm X) (q : H →* Perm Y),
    SquareCover (orbitAction H i) p → SquareCover (orbitAction H j) q → p.ker ≠ q.ker
  short : ∀ i b (u : orbit H i ≃ Fin b × Fin 2) (p : H →* Perm (Fin b)), b < 10 →
    (∀ g k, (u (orbitAction H i g k)).1 = p g (u k).1) → IsPreprimitive p.range (Fin b)
  partner : ∀ i b (u : orbit H i ≃ Fin b × Fin 2) (p : H →* Perm (Fin b)), 5 ≤ b →
    (∀ g k, (u (orbitAction H i g k)).1 = p g (u k).1) → alternatingGroup (Fin b) ≤ p.range →
    ∃ j, Disjoint (orbit H i) (orbit H j) ∧
      Fintype.card p.range < Fintype.card (orbitAction H j).range ∧
      ∃ f : (orbitAction H j).range →* p.range, Function.Surjective f ∧
        f.comp (orbitAction H j).rangeRestrict = p.rangeRestrict

theorem Minimal.pair_restrictions [NeZero n] {H : Subgroup (Perm (Fin n))}
    (h : Minimal H) (hb : SignedBlocks) : PairRestrictions H := by
  constructor
  · intro ht hn hp
    simpa only [Fintype.card_fin] using h.small_pair_cover hb ht (by simpa using hn) hp
  · intro he ht
    exact six_top_order ((Fintype.card_fin _).trans he) ht
  · intro i j hd X Y _ _ _ _ p q hp hq
    exact h.distinct_covers hd hp hq
  · intro i b u p hlt hp
    exact h.short_pair_primitive hlt hp
  intro i b u p hle hp ha
  exact h.pair_partner hb hle hp ha

def PairComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H →
    OrbitProfile H → BlockRestrictions H → PairRestrictions H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A → immanant ρ.character A ≤ A.permanent

theorem Minimal.eliminate_pairs [NeZero n] {H : Subgroup (Perm (Fin n))} (h : Minimal H)
    (hb : SignedBlocks) (hs : PairComparisons) : False := by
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
    (h.pair_restrictions hb) V ρ hi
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

theorem residual_iff_pairs : ResidualComparisons ↔ PairComparisons := by
  constructor
  · intro h hb n _ H hn hd ho hr hp ha _
    exact h hb n H hn hd ho hr hp ha
  intro h
  apply equalBlockReduction_iff_residual.mp
  refine ⟨necessity,?_⟩
  intro hb
  apply induction_principle
  intro J _ _ _ N hm
  obtain ⟨H,hH,_⟩ := hm.on_letters (Fintype.equivFin J).symm
  exact hH.eliminate_pairs hb h

end Lieb.Reduction
