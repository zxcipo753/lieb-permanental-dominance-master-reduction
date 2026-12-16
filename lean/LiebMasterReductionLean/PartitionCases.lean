module

public import LiebMasterReductionLean.PairCases
public import LiebMasterReductionLean.BasePartition

/-! A failing comparison needs a strict gap at every positive scaling.
The fourth-power test below concerns the original twelve-letter Gram. -/
@[expose] public section
noncomputable section
open Equiv Matrix MulAction
open scoped Classical ComplexOrder Pointwise
namespace Lieb.Reduction

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {A : Square n}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V}

def ScalingGap (A : Square n) (k : ℕ) : Prop :=
  ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
    A.permanent.re ^ k < ∏ i, ∑ j, ‖A i j‖ ^ k * (u j / u i)

theorem gap_of_failure (hw : Witness H ρ.character A)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) {k d : ℕ} [NeZero k]
    (hp : BasePartition H k d) : ScalingGap A k := by
  intro u hu
  apply lt_of_not_ge
  intro h
  exact hf (of_vector ρ hw.psd (vector_of_absolute hw.psd
    (hp.absolute hw.psd hw.unit u hu h))).2

theorem small_pair_comparison [NeZero n] (hr : PairRestrictions H) (ht : TransitiveLetters H)
    (hn : n < 14) (hi : ¬ IsPreprimitive H (Fin n)) (hw : Witness H ρ.character A)
    (hc : ¬ ScalingGap A 4) : immanant ρ.character A ≤ A.permanent := by
  by_contra hf
  exact hc (gap_of_failure hw hf (hr.small ht hn hi).2.partition)

def PartitionComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H →
    OrbitProfile H → BlockRestrictions H → PairRestrictions H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A →
        (∀ k d : ℕ, [NeZero k] → BasePartition H k d → ScalingGap A k) →
        (TransitiveLetters H → n < 14 → ¬ IsPreprimitive H (Fin n) → ScalingGap A 4) →
        immanant ρ.character A ≤ A.permanent

theorem residual_iff_partitions : ResidualComparisons ↔ PartitionComparisons := by
  rw [residual_iff_pairs]
  constructor
  · intro h hb m _ K hn hd ho hr hp ha hq W _ _ _ σ hi hh hk hv ht B hw _ _
    exact h hb m K hn hd ho hr hp ha hq W σ hi hh hk hv ht B hw
  intro h hb m _ K hn hd ho hr hp ha hq W _ _ _ σ hi hh hk hv ht B hw
  by_contra hf
  exact hf (h hb m K hn hd ho hr hp ha hq W σ hi hh hk hv ht B hw
    (fun _ _ _ => gap_of_failure hw hf)
    (fun htr hs him => gap_of_failure hw hf (hq.small htr hs him).2.partition))

end Lieb.Reduction
