module

public import LiebMasterReductionLean.Absolute
public import LiebMasterReductionLean.Pairing

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {b : ℕ}

abbrev PairWords (b : ℕ) := Perm (Fin b) × (Fin b → D8)

def mapPairs (p : PairWords b) : Perm (Fin b × Fin 4) :=
  Equiv.prodShear p.1 (fun i => (p.2 i).val)

theorem mapPairs_injective : Function.Injective (mapPairs (b:=b)) := by
  rintro ⟨σ,τ⟩ ⟨π,υ⟩ he
  have hh : wreathEquiv (σ, fun i => (τ i).val) =
      wreathEquiv (π, fun i => (υ i).val) := Subtype.ext he
  have h := wreathEquiv.injective hh
  have he₁ : σ = π := congrArg Prod.fst h
  have he₂ : (fun i => (τ i).val) = (fun i => (υ i).val) := congrArg Prod.snd h
  exact Prod.ext he₁ (funext fun i => Subtype.ext (congrFun he₂ i))

/-- The unsigned D₈ price is exactly the sum over all allowed full maps. -/
theorem pair_full_sum (A : Pack 4 b) :
    ∑ p : PairWords b, ‖term A (mapPairs p)‖ = (prices A pairAbs).permanent := by
  rw [Fintype.sum_prod_type, perm_rows]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = ∏ i, ∑ g : D8, ‖term (block A i (σ i)) g.val‖
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [term, Fintype.prod_prod_type, norm_prod]
  rfl

/-- Local choices need not be independent. Recording every map gives an
injection into all allowed words, even when the top fixes packets. -/
theorem record_pairs (H : Subgroup (Perm (Fin b × Fin 4)))
    (hr : ∀ g : H, ∃ p : PairWords b, mapPairs p = g.val) (A : Pack 4 b) :
    ∑ g : H, ‖term A g.val‖ ≤ (prices A pairAbs).permanent := by
  choose f hf using hr
  have hi : Function.Injective f := fun g h he =>
    Subtype.ext ((hf g).symm.trans ((congrArg mapPairs he).trans (hf h)))
  rw [← pair_full_sum]
  exact Finset.sum_le_sum_of_injOn f hi.injOn (Finset.subset_univ _)
    (fun i _ => by rw [hf]) (fun _ _ _ => norm_nonneg _)

theorem dihedral_step (hp : UnsignedTwoPair) (hb : 1 ≤ b)
    {H : Subgroup (Perm (Fin b × Fin 4))}
    (hr : ∀ g : H, ∃ p : PairWords b, mapPairs p = g.val)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) {A : Pack 4 b} (hA : A.PosSemidef) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent :=
  absolute_dominance ρ hA ((cast_mono (record_pairs H hr A)).trans (hp b hb A hA).2.2.2)

end Lieb
