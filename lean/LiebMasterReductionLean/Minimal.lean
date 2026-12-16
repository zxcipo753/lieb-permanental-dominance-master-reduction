module

public import LiebMasterReductionLean.VisiblePrices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The order used in the subgroup induction. -/
def Precedes (n m r s : ℕ) := n < r ∨ n = r ∧ m < s

structure Minimal (H : Subgroup (Perm I)) : Prop where
  failure : ¬ Upper H
  smaller : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (N : Subgroup (Perm J)),
    Precedes (Fintype.card J) (Fintype.card N) (Fintype.card I) (Fintype.card H) → Upper N

theorem Minimal.degree (h : Minimal H) : UpperBelow (Fintype.card I) :=
  fun J _ _ _ hj N => h.smaller J N (Or.inl hj)

theorem Minimal.order [Nonempty I] (h : Minimal H) {N : Subgroup (Perm I)} (hn : N < H) :
    Upper N := h.smaller _ N (Or.inr ⟨rfl, by
      apply Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion hn.le)
        (Subgroup.inclusion_injective _)
      intro he
      apply hn.not_ge
      intro g hg
      obtain ⟨k,hk⟩ := he ⟨g,hg⟩
      exact (show k.val = g from congrArg Subtype.val hk) ▸ k.property⟩)

def Failure (n m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (N : Subgroup (Perm J)), Fintype.card J = n ∧ Fintype.card N = m ∧ ¬ Upper N

theorem minimal_failure (h : ¬ Dominance) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (N : Subgroup (Perm J)), Minimal N := by
  classical
  have ht : ∃ n, ∃ m, Failure n m := by
    by_contra! hn
    apply h
    intro J _ _ _ N W _ _ _ σ hs A hp
    refine ⟨immanant_nonneg σ hp,?_⟩
    have hh : Upper N := by
      by_contra hu
      exact hn _ _ ⟨J,inferInstance,inferInstance,inferInstance,N,rfl,rfl,hu⟩
    exact hh W σ hs A hp
  have hu := Nat.find_spec ht
  obtain ⟨J,t,d,u,N,hj,hk,hh⟩ := Nat.find_spec hu
  refine ⟨J,t,d,u,N,hh,?_⟩
  intro K _ _ _ M he
  by_contra hm
  have hx : Failure (Fintype.card K) (Fintype.card M) :=
    ⟨K,inferInstance,inferInstance,inferInstance,M,rfl,rfl,hm⟩
  rw [hj,hk] at he
  rcases he with hl|⟨hl,hf⟩
  · exact Nat.find_min ht hl ⟨_,hx⟩
  rw [hl] at hx
  exact Nat.find_min hu hf hx

theorem induction_principle
    (step : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
      (N : Subgroup (Perm J)), Minimal N → False) :
    Dominance := by
  by_contra h
  obtain ⟨J,_,_,_,N,hN⟩ := minimal_failure h
  exact step J N hN

end Reduction
end Lieb
