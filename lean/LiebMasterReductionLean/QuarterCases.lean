module
public import LiebMasterReductionLean.PartitionCases
public import LiebMasterReductionLean.QuarterBase

/-! The imprimitive degree-twelve comparison and the resulting cutoff. -/
@[expose] public section
noncomputable section
open Equiv MulAction Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

theorem no_four_gap {A : Square n} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ¬ ScalingGap A 4 := by
  obtain ⟨u,hu',he⟩ := fourth_rows hp hu
  exact fun h => he.not_gt (h u hu')

theorem SixPairCover.upper (ht : TransitiveLetters H) (hc : SixPairCover H) : Upper H := by
  obtain ⟨e,he⟩ := hc.partition
  have hn := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hn
  have : Nonempty (Fin n) := ⟨e (0,0)⟩
  intro V _ _ _ ρ _ A hp
  exact (of_vector ρ hp (QuarterBase.vector ht (he 0) hn.le hp)).2

theorem double_cover_test : DoubleCoverTest := fun _ ht hc => hc.upper ht

theorem Minimal.primitive_fourteen [NeZero n] (h : Minimal H) (hb : SignedBlocks)
    (hn : n < 14) : IsPreprimitive H (Fin n) := by
  obtain ⟨ht,_⟩ := (h.cases_fin hb).resolve_right (fun hc => hn.not_ge hc.size)
  by_contra hi
  exact h.failure (((h.pair_restrictions hb).small ht hn hi).2.upper ht)

theorem upper_below_fourteen_iff_primitive (hb : SignedBlocks) :
    UpperBelow 14 ↔ PrimitiveTests 14 := by
  rw [upper_below_fourteen_covers hb]
  exact ⟨And.left,fun h => ⟨h,double_cover_test⟩⟩

structure QuarterRestrictions (H : Subgroup (Perm (Fin n))) : Prop where
  small : n < 14 → IsPreprimitive H (Fin n)
  transitive : TransitiveLetters H → ∀ k (b : Fin k → Fin n), Determines H b → n < 4*k
  images : ∀ i k (b : Fin k → orbit H i),
    Determines (orbitAction H i).range b → Fintype.card (orbit H i) < 4*k

theorem Minimal.quarter_restrictions [NeZero n] (h : Minimal H) (hb : SignedBlocks) :
    QuarterRestrictions H := by
  refine ⟨h.primitive_fourteen hb,fun ht _ _ he => ?_,fun i _ _ he => h.quarter_orbit_base i he⟩
  simpa only [Fintype.card_fin] using h.quarter_base ht he

def QuarterComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H → OrbitProfile H → BlockRestrictions H →
    PairRestrictions H → QuarterRestrictions H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A → immanant ρ.character A ≤ A.permanent

theorem residual_iff_quarter : ResidualComparisons ↔ QuarterComparisons := by
  rw [residual_iff_pairs]
  constructor
  · intro h hb m _ K hn hd ho hr hp ha hq _
    exact h hb m K hn hd ho hr hp ha hq
  intro h hb m _ K hn hd ho hr hp ha hq V _ _ _ ρ hi hh hk hv ht A hw
  by_contra hf
  have hbase (ht' : TransitiveLetters K) (k : ℕ) (b : Fin k → Fin m) (hh : Determines K b) :
      m < 4*k := by
    by_contra! hl
    exact hf (of_vector ρ hw.psd (QuarterBase.vector ht' hh (by simpa using hl) hw.psd)).2
  have hm : QuarterRestrictions K := by
    refine ⟨?_,hbase,?_⟩
    · intro hs
      by_contra hi'
      obtain ⟨ht',_⟩ := ht.resolve_right (fun hc => hs.not_ge hc.size)
      exact hf (((hq.small ht' hs hi').2.upper ht') V ρ hi A hw.psd)
    intro i k b hb'
    have : Nonempty (orbit K i) := ⟨⟨i,mem_orbit_self i⟩⟩
    by_contra! hl
    exact hw.vector _ ⟨i,mem_orbit_self i⟩ (orbit_invariant K i)
      (QuarterBase.vector (orbit_transitive K i) hb' hl (hw.psd.submatrix _))
  exact hf (h hb m K hn hd ho hr hp ha hq hm
    V ρ hi hh hk hv ht A hw)

end Lieb.Reduction
