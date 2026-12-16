module

public import LiebMasterReductionLean.Padding

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


/-- Adding eight independent orthogonal packets removes the lower bound on
the number of packets in the signed comparison, even on a singular input. -/
theorem signed_all {a b : ℕ} (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4)
    {A : Pack a b} (hp : A.PosSemidef) :
    (prices A permanent).permanent ≤ A.permanent := by
  have : NeZero a := ⟨by omega⟩
  have hh := hs a (b+8) ha (by omega) _ (Padding.positive hp 8)
  rw [← perm_reindex _ (finSumFinEquiv : Fin b ⊕ Fin 8 ≃ Fin (b+8)),Padding.inner,
    direct_permanent (signed_kernel_psd hp) PosSemidef.one,permanent_one,mul_one,
    Padding.permanent_eq hp] at hh
  exact hh

theorem signed_all_iff : SignedBlocks ↔ ∀ a b : ℕ, (a = 2 ∨ a = 3 ∨ a = 4) →
    ∀ A : Pack a b, A.PosSemidef → (prices A permanent).permanent ≤ A.permanent :=
  ⟨fun hs _ _ ha _ hp => signed_all hs ha hp, fun hs a b ha _ => hs a b ha⟩

variable {a b : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (Perm (Fin b ⊕ J))}

namespace Components
variable [NeZero a] (c : Components G) {A : Joint a b J}

theorem bosonic_any (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 1 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ρ : Representation ℂ (c.liftGroup a) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.project a g = 1 → ρ g = 1) (hA : A.PosSemidef) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  obtain ⟨σ,hσ,he⟩ := c.bosonic_descent ρ hρ hk
  refine ⟨immanant_nonneg ρ hA, ?_⟩
  rw [he]
  have ho : (orbitGram A).PosSemidef := hA.submatrix _
  exact small_action_bound (by omega) (by omega) ih σ hσ hA _
    (signed_kernel_psd ho) (signed_all hs ha ho)

theorem tied_any (hs : SignedBlocks) (ha : a = 3 ∨ a = 4) (hb : 1 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ε : G →* ℤˣ) (ρ : Representation ℂ (paritySubgroup (c.tieSign a ε)) V)
    (hρ : ρ.IsIrreducible) (hk : ∀ g, c.tiedProjection a ε g = 1 → ρ g = 1)
    (hA : A.PosSemidef) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  have ha' : 2 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  obtain ⟨σ,hσ,he⟩ := c.tied_descent ha' hb' ε ρ hρ hk
  refine ⟨immanant_nonneg ρ hA, ?_⟩
  rw [he]
  have ho : (orbitGram A).PosSemidef := hA.submatrix _
  have h := determinant_kernel_psd ho
  have hp := small_action_bound ha' hb' ih σ hσ hA _
    (signed_kernel_psd ho) (signed_all hs (Or.inr ha) ho)
  have hx := small_action_bound ha' hb' ih _ (twist_irreducible σ hσ (signCast.comp ε)) hA _
    h ((perm_le_modulus h).trans (determinant_packets (by omega) ho))
  exact (div_le_iff₀ (by norm_num : (0 : ℂ) < 2)).mpr
    ((add_le_add hp hx).trans (by rw [mul_two]))

end Components
end Lieb
