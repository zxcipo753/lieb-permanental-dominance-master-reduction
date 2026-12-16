module

public import LiebMasterReductionLean.LinkedPhase

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Descent through a surjection. The right inverse used to define the
representation does not have to respect multiplication. -/
theorem descend_irreducible {H G : Type} [Group H] [Group G]
    (p : H →* G) (hp : Function.Surjective p) (ρ : Representation ℂ H V)
    (hρ : ρ.IsIrreducible) (hk : ∀ g, p g = 1 → ρ g = 1) :
    ∃ σ : Representation ℂ G V, σ.IsIrreducible ∧ ∀ g, ρ g = σ (p g) := by
  have he (g h : H) (hgh : p g = p h) : ρ g = ρ h := by
    have h0 := hk (g*h⁻¹) (by rw [map_mul, map_inv, hgh, mul_inv_cancel])
    calc
      ρ g = ρ (g*h⁻¹) * ρ h := by rw [← map_mul, inv_mul_cancel_right]
      _ = ρ h := by rw [h0, one_mul]
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  let σ : Representation ℂ G V :=
    { toFun := fun g => ρ (s g)
      map_one' := hk _ (hs _)
      map_mul' := by
        intro g h
        rw [← map_mul]
        exact he _ _ (by rw [hs, map_mul, hs, hs]) }
  have hf (g : H) : ρ g = σ (p g) := he _ _ (hs _).symm
  refine ⟨σ, ?_, hf⟩
  have hn : (⊥ : Submodule ℂ V) ≠ ⊤ := fun e =>
    (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (Subrepresentation.toSubmodule_injective e)
  have : Nontrivial (Subrepresentation σ) :=
    ⟨⊥, ⊤, fun e => hn (congrArg Subrepresentation.toSubmodule e)⟩
  refine ⟨fun W => ?_⟩
  let U : Subrepresentation ρ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        rw [hf]
        exact W.apply_mem_toSubmodule _ hv }
  rcases eq_bot_or_eq_top U with h|h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h))

namespace Components

variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

theorem project_surjective (a : ℕ) [NeZero a] : Function.Surjective (c.project a) :=
  fun g => ⟨c.coordinates a (g,1), c.project_apply _ _⟩

def tiedProjection (a : ℕ) [NeZero a] (ε : G →* ℤˣ) : paritySubgroup (c.tieSign a ε) →* G :=
  (c.project a).comp (parityInclusion (c.tieSign a ε))

theorem total_apply (g : G) (τ : Word a b) :
    c.total a (c.coordinates a (g,τ)) = ∏ i, Perm.sign (τ i) := by
  simp [total, wordCharacter]

theorem tied_surjective (ha : 2 ≤ a) (hb : 1 ≤ b) (ε : G →* ℤˣ) :
    Function.Surjective (c.tiedProjection a ε) := by
  have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.mpr ha
  have : NeZero b := ⟨by omega⟩
  intro g
  obtain ⟨σ,hσ⟩ := Perm.sign_surjective (Fin a) (ε g)
  let τ : Word a b := fun i => if i = 0 then σ else 1
  have ht : ∏ i, Perm.sign (τ i) = ε g := by simp [τ, apply_ite Perm.sign, hσ]
  let h := c.coordinates a (g,τ)
  have hh : h ∈ (c.tieSign a ε).ker := by
    rw [MonoidHom.mem_ker, tieSign, MonoidHom.mul_apply, MonoidHom.comp_apply]
    unfold h
    rw [c.total_apply, c.project_apply, ht, Int.units_mul_self]
  exact ⟨⟨h.val,h,hh,rfl⟩, c.project_apply g τ⟩

variable [Fintype J] [DecidableEq J] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem bosonic_descent (ρ : Representation ℂ (c.liftGroup a) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.project a g = 1 → ρ g = 1) :
    ∃ σ : Representation ℂ G V, σ.IsIrreducible ∧ ∀ A : Joint a b J,
      immanant ρ.character A = immanant σ.character (reducedGram A permanent) := by
  obtain ⟨σ,hσ,he⟩ := descend_irreducible _ (c.project_surjective a) ρ hρ hk
  refine ⟨σ,hσ,fun A => ?_⟩
  have hc : ρ.character = fun g => σ.character (c.project a g) :=
    funext fun g => congrArg (LinearMap.trace ℂ V) (he g)
  rw [hc, c.permanent_identity]

theorem exterior_descent (ρ : Representation ℂ (c.liftGroup a) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.project a g = 1 → ρ g = signCast (c.total a g) • 1) :
    ∃ σ : Representation ℂ G V, σ.IsIrreducible ∧ ∀ A : Joint a b J,
      immanant ρ.character A = immanant σ.character (reducedGram A det) := by
  let w := signCast.comp (c.total a)
  have hw (g : c.liftGroup a) : w g * w g = 1 := by
    unfold w
    rw [MonoidHom.comp_apply, ← map_mul, Int.units_mul_self, map_one]
  have ht (g) (hg : c.project a g = 1) : twist ρ w g = 1 := by
    change w g • ρ g = 1
    rw [hk g hg]
    change w g • w g • (1 : Module.End ℂ V) = 1
    rw [← mul_smul, hw, one_smul]
  obtain ⟨σ,hσ,he⟩ := descend_irreducible _ (c.project_surjective a) _
    (twist_irreducible ρ hρ w) ht
  refine ⟨σ,hσ,fun A => ?_⟩
  have hc : ρ.character = fun g => σ.character (c.project a g) * signCast (c.total a g) := by
    funext g
    change ρ.character g = σ.character (c.project a g) * w g
    rw [show σ.character (c.project a g) = (twist ρ w).character g from
      congrArg (LinearMap.trace ℂ V) (he g).symm, twist_character]
    rw [mul_assoc, hw, mul_one]
  rw [hc, c.determinant_identity]

theorem tied_descent (ha : 2 ≤ a) (hb : 1 ≤ b) (ε : G →* ℤˣ)
    (ρ : Representation ℂ (paritySubgroup (c.tieSign a ε)) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.tiedProjection a ε g = 1 → ρ g = 1) :
    ∃ σ : Representation ℂ G V, σ.IsIrreducible ∧ ∀ A : Joint a b J,
      immanant ρ.character A = (immanant σ.character (reducedGram A permanent) +
        immanant (twist σ (signCast.comp ε)).character (reducedGram A det)) / 2 := by
  obtain ⟨σ,hσ,he⟩ := descend_irreducible _ (c.tied_surjective ha hb ε) ρ hρ hk
  refine ⟨σ,hσ,fun A => ?_⟩
  have hc : ρ.character = fun g => σ.character (c.tiedProjection a ε g) :=
    funext fun g => congrArg (LinearMap.trace ℂ V) (he g)
  rw [hc, twist_character]
  exact c.tied_identity A σ.character ε

end Components
end Lieb
