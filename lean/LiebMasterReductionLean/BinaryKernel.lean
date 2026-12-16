module

public import LiebMasterReductionLean.SquareComparison

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open Reduction SignCode

theorem binary_even (τ : Perm (Fin 2)) (h : Perm.sign τ = 1) : τ = 1 := by
  have ht : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have he : τ = 1 ∨ τ = Equiv.swap 0 1 := by
    generalize h₀ : τ 0 = i at ht
    generalize h₁ : τ 1 = j at ht
    fin_cases i <;> fin_cases j
    · contradiction
    · left; apply Perm.ext; intro k; fin_cases k <;> [exact h₀; exact h₁]
    · right; apply Perm.ext; intro k; fin_cases k <;> [exact h₀; exact h₁]
    contradiction
  rcases he with h₁|h₁
  · exact h₁
  rw [h₁,Perm.sign_swap (by decide)] at h
  exact absurd h (by decide)

variable {b : ℕ} [NeZero b] {J : Type} [Fintype J] [DecidableEq J]
  {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)
  {H : Subgroup (Perm ((Fin b × Fin 2) ⊕ J))} (h : H ≤ c.liftGroup 2)

omit [Fintype J] [DecidableEq J] [NeZero b] in
theorem trivial_binary (g : c.liftGroup 2) (hg : c.project 2 g = 1) (hk : c.pattern g = 1) :
    g = 1 := by
  obtain ⟨⟨u,τ⟩,rfl⟩ := (c.coordinates 2).surjective g
  rw [project_apply] at hg
  subst u
  have he : τ = 1 := by
    funext i
    refine binary_even (τ i) ?_
    rw [← pattern_apply c (1:G) τ i,hk]
    rfl
  rw [he]
  apply Subtype.ext
  change c.act (1:G) (1 : Word 2 b) = 1
  rw [act,map_one,map_one]
  exact Perm.ext fun z => by cases z <;> rfl

theorem binary_compare (hb : SignedBlocks) (hm : Minimal H)
    (hs : Function.Surjective ((c.project 2).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup 2, c.project 2 k = 1 → c.total 2 k = 1 → k.val ∈ H)
    (ht : Movers c.top)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} (hi : ρ.IsIrreducible)
    {A : Joint 2 b J} (hp : A.PosSemidef)
    (hd : (prices (orbitGram A) det).permanent ≤ (orbitGram A).permanent) :
    immanant ρ.character A ≤ A.permanent := by
  refine c.signed_supported h hb hm le_rfl hs he ht hi hp ?_ (Or.inl rfl) hd
  intro g hg hk
  have heq : g = 1 := Subgroup.inclusion_injective h
    ((c.trivial_binary (Subgroup.inclusion h g) hg hk).trans (map_one _).symm)
  rw [heq,map_one]

end Components
end Lieb
