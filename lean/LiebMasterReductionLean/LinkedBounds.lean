module

public import LiebMasterReductionLean.Descent

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

/-- Strictly smaller degrees in the induction of Section 6. -/
def UpperBelow (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I < n →
    ∀ (G : Subgroup (Perm I)) (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ G V), ρ.IsIrreducible →
      ∀ A : Matrix I I ℂ, A.PosSemidef → immanant ρ.character A ≤ A.permanent

variable {a b : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Subgroup (Perm (Fin b ⊕ J))}

theorem small_action_bound (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (σ : Representation ℂ G V) (hσ : σ.IsIrreducible)
    {A : Joint a b J} (hA : A.PosSemidef) (f : Square a → ℂ)
    (hf : (prices (orbitGram A) f).PosSemidef)
    (h : (prices (orbitGram A) f).permanent ≤ (orbitGram A).permanent) :
    immanant σ.character (reducedGram A f) ≤ A.permanent := by
  have : NeZero b := ⟨by omega⟩
  have hlt : Fintype.card (Fin b ⊕ J) < b*a + Fintype.card J := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_lt_add_right (by nlinarith) _
  exact (reduced_bound hA σ.character (fun C hc =>
    ⟨immanant_nonneg _ hc, ih _ hlt G V σ hσ C hc⟩) f hf h).2

namespace Components
variable [NeZero a] (c : Components G) {A : Joint a b J}

/-- The ordinary scalar branch in the open range uses precisely P3 on
the selected orbit. All residual character bounds are in smaller degree. -/
theorem bosonic_bound (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 8 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ρ : Representation ℂ (c.liftGroup a) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.project a g = 1 → ρ g = 1) (hA : A.PosSemidef) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  obtain ⟨σ,hσ,he⟩ := c.bosonic_descent ρ hρ hk
  refine ⟨immanant_nonneg ρ hA, ?_⟩
  rw [he]
  have ho : (orbitGram A).PosSemidef := hA.submatrix _
  exact small_action_bound (by omega) (by omega) ih σ hσ hA _
    (signed_kernel_psd ho) (hs a b ha hb _ ho)

theorem exterior_bound (ha : 2 ≤ a) (hb : 1 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ρ : Representation ℂ (c.liftGroup a) V) (hρ : ρ.IsIrreducible)
    (hk : ∀ g, c.project a g = 1 → ρ g = signCast (c.total a g) • 1)
    (hA : A.PosSemidef)
    (hd : ((modulus (prices (orbitGram A) det)).permanent : ℂ) ≤ (orbitGram A).permanent) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  obtain ⟨σ,hσ,he⟩ := c.exterior_descent ρ hρ hk
  refine ⟨immanant_nonneg ρ hA, ?_⟩
  rw [he]
  have ho : (orbitGram A).PosSemidef := hA.submatrix _
  have h := determinant_kernel_psd ho
  exact small_action_bound ha hb ih σ hσ hA _ h ((perm_le_modulus h).trans hd)

/-- Tied total parity, allowing linkage to the complementary action as
well as to the top. The determinant estimate is displayed as an input. -/
theorem tied_bound (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 8 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ε : G →* ℤˣ) (ρ : Representation ℂ (paritySubgroup (c.tieSign a ε)) V)
    (hρ : ρ.IsIrreducible) (hk : ∀ g, c.tiedProjection a ε g = 1 → ρ g = 1)
    (hA : A.PosSemidef)
    (hd : ((modulus (prices (orbitGram A) det)).permanent : ℂ) ≤ (orbitGram A).permanent) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  have ha' : 2 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  obtain ⟨σ,hσ,he⟩ := c.tied_descent ha' hb' ε ρ hρ hk
  refine ⟨immanant_nonneg ρ hA, ?_⟩
  rw [he]
  have ho : (orbitGram A).PosSemidef := hA.submatrix _
  have h := determinant_kernel_psd ho
  have hp := small_action_bound ha' hb' ih σ hσ hA _
    (signed_kernel_psd ho) (hs a b ha hb _ ho)
  have hx := small_action_bound ha' hb' ih _ (twist_irreducible σ hσ (signCast.comp ε)) hA _
    h ((perm_le_modulus h).trans hd)
  exact (div_le_iff₀ (by norm_num : (0 : ℂ) < 2)).mpr
    ((add_le_add hp hx).trans (by rw [mul_two]))

end Components
end Lieb
