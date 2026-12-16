module

public import LiebMasterReductionLean.LiftRestriction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

variable [Fintype J] [DecidableEq J] [NeZero b] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V} {A : Joint a b J}

omit [NeZero b] in
theorem tied_permanent (hs : SignedBlocks) (ha : a = 2 ∨ a = 3 ∨ a = 4) (hb : 1 ≤ b)
    (ih : UpperBelow (b*a + Fintype.card J))
    (ε : G →* ℤˣ) (ρ : Representation ℂ (paritySubgroup (c.tieSign a ε)) V)
    (hρ : ρ.IsIrreducible) (hk : ∀ g, c.tiedProjection a ε g = 1 → ρ g = 1)
    (hA : A.PosSemidef)
    (hd : (prices (orbitGram A) det).permanent ≤ (orbitGram A).permanent) :
    0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent := by
  have ha' : 2 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  obtain ⟨σ,hσ,he⟩ := c.tied_descent ha' hb' ε ρ hρ hk
  refine ⟨immanant_nonneg ρ hA, ?_⟩
  rw [he]
  have ho : (orbitGram A).PosSemidef := hA.submatrix _
  have h := determinant_kernel_psd ho
  have hp := small_action_bound ha' hb' ih σ hσ hA _
    (signed_kernel_psd ho) (signed_all hs ha ho)
  have hx := small_action_bound ha' hb' ih _ (twist_irreducible σ hσ (signCast.comp ε)) hA _
    h hd
  exact (div_le_iff₀ (by norm_num : (0 : ℂ) < 2)).mpr
    ((add_le_add hp hx).trans (by rw [mul_two]))

theorem signed_supported (hb : SignedBlocks)
    (hm : Minimal H) (ha : 2 ≤ a)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : Movers c.top) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hk : ∀ g : H, c.project a (Subgroup.inclusion h g) = 1 →
      c.pattern (Subgroup.inclusion h g) = 1 → ρ g = 1)
    (ha' : a = 2 ∨ a = 3 ∨ a = 4)
    (hd : (prices (orbitGram A) det).permanent ≤ (orbitGram A).permanent) :
    immanant ρ.character A ≤ A.permanent := by
  by_contra hf
  have hw := c.phases h hm ha hs he ht hi hp hk hf
  have hu := smaller_image hm
  have hb' : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  rcases c.parity_alternatives h hs he with h₁|⟨ε,h₁⟩
  · subst H
    rcases hw with hw|hw
    · exact hf (c.bosonic_any hb ha' hb' hu ρ hi hw hp).2
    obtain ⟨σ,hσ,hσ'⟩ := c.exterior_descent ρ hi hw
    apply hf
    rw [hσ']
    exact small_action_bound ha hb' hu σ hσ hp _ (determinant_kernel_psd (hp.submatrix _)) hd
  subst H
  refine hf (c.tied_permanent hb ha' hb' hu ε ρ hi ?_ hp hd).2
  intro g hg
  rcases hw with hw|hw
  · exact hw g hg
  have heq := hw g hg
  change ρ g = signCast (c.total a (parityInclusion (c.tieSign a ε) g)) • _ at heq
  rwa [c.tied_even ε hg,map_one,one_smul] at heq

theorem signed_large (hb : SignedBlocks) (ha' : a = 3 ∨ a = 4)
    (hm : Minimal H)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : Movers c.top) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hk : ∀ g : H, c.project a (Subgroup.inclusion h g) = 1 →
      c.pattern (Subgroup.inclusion h g) = 1 → ρ g = 1) :
    immanant ρ.character A ≤ A.permanent :=
  c.signed_supported h hb hm (by omega) hs he ht hi hp hk (Or.inr ha')
    ((perm_le_modulus (determinant_kernel_psd (hp.submatrix _))).trans
      (determinant_packets (by omega) (hp.submatrix _)))

end Components
end Lieb
