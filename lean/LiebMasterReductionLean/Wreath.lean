module

public import LiebMasterReductionLean.SpecGate

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

/-- Row-indexed expansion. Mathlib indexes each product by its target slot. -/
theorem perm_rows {I R : Type} [Fintype I] [DecidableEq I] [CommSemiring R]
    (A : Matrix I I R) : A.permanent = ∑ g : Perm I, ∏ r, A r (g r) :=
  (permanent_transpose A).symm

section Wreath
variable {a b : ℕ}

/-- All packet permutations, with an independent local map at each source. -/
def wreath (a b : ℕ) : Subgroup (Perm (Fin b × Fin a)) where
  carrier := {g | ∃ (σ : Perm (Fin b)) (τ : Fin b → Perm (Fin a)), g = prodShear σ τ}
  one_mem' := ⟨1, fun _ => 1, by ext x <;> rfl⟩
  mul_mem' := by
    rintro _ _ ⟨σ, τ, rfl⟩ ⟨σ', τ', rfl⟩
    exact ⟨σ * σ', fun i => τ (σ' i) * τ' i, Perm.ext fun _ => rfl⟩
  inv_mem' := by
    rintro _ ⟨σ, τ, rfl⟩
    exact ⟨σ⁻¹, fun i => (τ (σ⁻¹ i))⁻¹, Perm.ext fun _ => rfl⟩

def wreathMap (p : Perm (Fin b) × (Fin b → Perm (Fin a))) : wreath a b :=
  ⟨prodShear p.1 p.2, p.1, p.2, rfl⟩

def wreathEquiv [NeZero a] :
    (Perm (Fin b) × (Fin b → Perm (Fin a))) ≃ wreath a b :=
  Equiv.ofBijective wreathMap (by
    constructor
    · rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ h
      have he (i : Fin b) (r : Fin a) :=
        congrArg (fun g : wreath a b => g.val (i, r)) h
      exact Prod.ext (Perm.ext fun i => congrArg Prod.fst (he i 0))
        (funext fun i => Perm.ext fun r => congrArg Prod.snd (he i r))
    · rintro ⟨g, σ, τ, rfl⟩
      exact ⟨(σ, τ), rfl⟩)

/-- Independent sums over the local bijections. No positivity assumption. -/
theorem signed_expansion [NeZero a] (A : Pack a b) :
    ∑ g : wreath a b, term A g.val = (prices A permanent).permanent := by
  rw [← (wreathEquiv (a := a) (b := b)).sum_comp (fun g => term A g.val),
    Fintype.sum_prod_type, perm_rows]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∑ τ : Fin b → Perm (Fin a), ∏ x, A x (prodShear σ τ x)) =
    ∏ i, (block A i (σ i)).permanent
  simp_rw [perm_rows]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun τ _ => Fintype.prod_prod_type _

end Wreath

theorem line_irreducible {G : Type} [Group G] (ρ : Representation ℂ G ℂ) :
    ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun W => ?_⟩
  rcases eq_bot_or_eq_top W.toSubmodule with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

theorem trivial_immanant {I : Type} [Fintype I] [DecidableEq I]
    (H : Subgroup (Perm I)) (A : Matrix I I ℂ) :
    immanant (Representation.trivial ℂ H ℂ).character A = ∑ g : H, term A g.val := by
  have h (g : H) : (Representation.trivial ℂ H ℂ).character g = 1 := by
    change LinearMap.trace ℂ ℂ 1 = 1
    simp
  simp only [immanant, h, inv_one, one_mul]

/-- Necessity holds even without the lower cutoff or restriction on block size. -/
theorem all_signed_of_dominance (h : Dominance) {a b : ℕ} [NeZero a] [NeZero b]
    (A : Pack a b) (hA : A.PosSemidef) :
    0 ≤ (prices A permanent).permanent ∧ (prices A permanent).permanent ≤ A.permanent := by
  rw [← signed_expansion, ← trivial_immanant]
  exact h _ _ ℂ _ (line_irreducible _) A hA

/-- Theorem 1.1, forward implication. -/
theorem necessity : Dominance → SignedBlocks := by
  intro h a b ha hb A hA
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  exact (all_signed_of_dominance h A hA).2

end Lieb
