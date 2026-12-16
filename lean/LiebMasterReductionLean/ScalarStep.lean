module

public import LiebMasterReductionLean.Parity

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

section Twist
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Tensor by a line, realized on the original representation space. -/
def twist (ρ : Representation ℂ G V) (w : G →* ℂ) : Representation ℂ G V where
  toFun g := w g • ρ g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, mul_smul]

theorem twist_character [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (w : G →* ℂ) :
    (twist ρ w).character = fun g => ρ.character g * w g := by
  funext g
  change LinearMap.trace ℂ V (w g • ρ g) = LinearMap.trace ℂ V (ρ g) * w g
  rw [map_smul, smul_eq_mul, mul_comm]

theorem twist_irreducible (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (w : G →* ℂ) :
    (twist ρ w).IsIrreducible := by
  have hn : (⊥ : Submodule ℂ V) ≠ ⊤ := fun e =>
    (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (Subrepresentation.toSubmodule_injective e)
  have : Nontrivial (Subrepresentation (twist ρ w)) :=
    ⟨⊥, ⊤, fun e => hn (congrArg Subrepresentation.toSubmodule e)⟩
  refine ⟨fun W => ?_⟩
  let U : Subrepresentation ρ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        have hw : w g • ρ g v ∈ W.toSubmodule := W.apply_mem_toSubmodule g hv
        have he := W.toSubmodule.smul_mem (w g⁻¹) hw
        rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at he }
  rcases eq_bot_or_eq_top U with h|h
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h))

end Twist

variable {a b : ℕ} [NeZero a] {G : Subgroup (Perm (Fin b))}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Scalar bosonic branch with an arbitrary top. The induction hypothesis
is needed only for the top representation on b letters. -/
theorem signed_step (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 8 ≤ b)
    (ρ : Representation ℂ G V)
    (ht : ∀ C : Square b, C.PosSemidef → immanant ρ.character C ≤ C.permanent)
    {A : Pack a b} (hA : A.PosSemidef) :
    0 ≤ immanant (inflateTop a ρ.character) A ∧ immanant (inflateTop a ρ.character) A ≤ A.permanent := by
  rw [scalar_permanent]
  have hp := signed_kernel_psd hA
  exact ⟨immanant_nonneg ρ hp, (ht _ hp).trans (hs a b ha hb A hA)⟩

/-- Total-parity branch. Both smaller irreducible types have the same
dimension. The determinant input is the modulus bound of Proposition 6.2. -/
theorem tied_step (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 8 ≤ b)
    (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) (ε : G →* ℤˣ)
    (ht : ∀ σ : Representation ℂ G V, σ.IsIrreducible →
      ∀ C : Square b, C.PosSemidef → immanant σ.character C ≤ C.permanent)
    {A : Pack a b} (hA : A.PosSemidef)
    (hd : ((modulus (prices A det)).permanent : ℂ) ≤ A.permanent) :
    let χ := fun g : paritySubgroup (tie a ε) =>
      inflateTop a ρ.character (parityInclusion (tie a ε) g)
    0 ≤ immanant χ A ∧ immanant χ A ≤ A.permanent := by
  intro χ
  unfold χ
  rw [tied_identity]
  let σ := twist ρ (signCast.comp ε)
  have he : (fun t : G => ρ.character t * signCast (ε t)) = σ.character :=
    (twist_character ρ (signCast.comp ε)).symm
  rw [he]
  have hp := signed_kernel_psd hA
  have hd' := determinant_kernel_psd hA
  have h₁ := (ht ρ hρ _ hp).trans (hs _ _ ha hb A hA)
  have h₂ := (ht σ (twist_irreducible ρ hρ (signCast.comp ε)) _ hd').trans ((perm_le_modulus hd').trans hd)
  constructor
  · exact div_nonneg (add_nonneg (immanant_nonneg ρ hp) (immanant_nonneg σ hd')) (by norm_num)
  · exact (div_le_iff₀ (by norm_num : (0:ℂ) < 2)).mpr
      ((add_le_add h₁ h₂).trans (by rw [mul_two]))

end Lieb
