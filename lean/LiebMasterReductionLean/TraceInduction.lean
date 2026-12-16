module

public import LiebMasterReductionLean.TraceSplit

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def Upper (H : Subgroup (Perm I)) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V), ρ.IsIrreducible →
    ∀ A : Matrix I I ℂ, A.PosSemidef → immanant ρ.character A ≤ A.permanent

omit [FiniteDimensional ℂ V] in
theorem irreducible_nontrivial {G : Type} [Group G] {ρ : Representation ℂ G V}
    (hρ : ρ.IsIrreducible) : Nontrivial V := by
  by_contra! hv
  have : Subsingleton V := hv
  exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

theorem trace_zero (ρ : Representation ℂ H V) (hn : finrank ℂ V = 0) (g : H) :
    ρ.character g = 0 := by
  have ht := (character_facts ρ).2 g
  simpa [hn] using ht

theorem upper_weighted (hh : Upper H) {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (ρ : Representation ℂ H V) :
    ∑ g, ρ.character g * term A g.val ≤ (finrank ℂ V : ℂ) * A.permanent := by
  generalize hd : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      simp [trace_zero ρ hz,hz]
    have hV : Nontrivial V := (finrank_pos_iff (R:=ℂ)).mp (by omega)
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⊥,⊤,fun e => (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤)
        (congrArg Subrepresentation.toSubmodule e)⟩
    by_cases hs : ρ.IsIrreducible
    · have hb := hh V ρ hs A hp
      rw [immanant,Representation.char_one,hd,← div_eq_inv_mul,
        div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)),mul_comm A.permanent] at hb
      exact hb
    have hex : ∃ W : Subrepresentation ρ, W ≠ ⊥ ∧ W ≠ ⊤ := by
      by_contra! h
      exact hs ⟨fun W => or_iff_not_imp_left.mpr (h W)⟩
    obtain ⟨W,hb,ht⟩ := hex
    have hu : W.toSubmodule ≠ ⊥ := fun e => hb (Subrepresentation.toSubmodule_injective e)
    have hv : W.toSubmodule ≠ ⊤ := fun e => ht (Subrepresentation.toSubmodule_injective e)
    have hd' := W.toSubmodule.finrank_quotient_add_finrank
    have hn := mt Submodule.finrank_eq_zero.mp hu
    have h₁ := ih _ ((Submodule.finrank_lt hv).trans_eq hd) W.toRepresentation rfl
    have h₂ := ih _ (by omega : finrank ℂ (V ⧸ W.toSubmodule) < n) W.quotient rfl
    simp_rw [character_add W,add_mul,Finset.sum_add_distrib]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← add_mul, ← Nat.cast_add,add_comm (finrank ℂ W.toSubmodule),hd',hd]

theorem upper_all (hh : Upper H) {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (ρ : Representation ℂ H V) : immanant ρ.character A ≤ A.permanent := by
  rw [immanant,Representation.char_one]
  by_cases hz : finrank ℂ V = 0
  · simpa [hz] using permanent_nonneg hp
  rw [← div_eq_inv_mul,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)),mul_comm A.permanent]
  exact upper_weighted hh hp ρ

end Reduction
end Lieb
