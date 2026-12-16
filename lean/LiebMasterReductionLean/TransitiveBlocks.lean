module

public import LiebMasterReductionLean.TransitiveSign

/-!
# Supported even total sign on an arbitrary transitive block system
-/

@[expose] public section
noncomputable section
open Equiv Matrix Module
open scoped Classical ComplexOrder
namespace Lieb.Components
open Reduction SignCode

variable {a b : ℕ} [NeZero a] [NeZero b] {J : Type} [Fintype J] [DecidableEq J]
  {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)
  {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

omit [Fintype J] [DecidableEq J] in
theorem block_fixed (g : H) (hg : g.val (Sum.inl (0,0)) = Sum.inl (0,0)) :
    c.top (c.project a (Subgroup.inclusion h g)) 0 = 0 := by
  obtain ⟨⟨u,τ⟩,hu⟩ := (c.coordinates a).surjective (Subgroup.inclusion h g)
  change (Subgroup.inclusion h g).val _ = _ at hg
  rw [← hu] at hg ⊢
  rw [project_apply]
  exact congrArg Prod.fst (Sum.inl_injective (β := J) (show
    Sum.inl (c.top u 0,τ 0 0) = Sum.inl (0,0) from hg))

theorem exclude_transitive (hb : SignedBlocks)
    (hm : Minimal H) (hb' : 2 ≤ b)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : ∀ j, ∃ g : G, c.top g 0 = j) (ha' : a = 2 ∨ a = 3 ∨ a = 4) : False := by
  have ha : 2 ≤ a := by omega
  have ht' (j) : ∃ g : H, c.top (c.project a (Subgroup.inclusion h g)) 0 = j := by
    obtain ⟨u,hu⟩ := ht j
    obtain ⟨g,rfl⟩ := hs u
    exact ⟨g,hu⟩
  apply hm.failure
  intro V _ _ _ ρ hi A hp
  by_contra hf
  have hk (g : H) (hg : c.project a (Subgroup.inclusion h g) = 1)
      (hp' : c.pattern (Subgroup.inclusion h g) = 1) : ρ g = 1 := by
    rcases ha' with rfl|ha'
    · have heq : g = 1 := Subgroup.inclusion_injective h
        ((c.trivial_binary (Subgroup.inclusion h g) hg hp').trans (map_one _).symm)
      rw [heq,map_one]
    exact c.alternating_killed h ha' hb' he hm hi hp hf g hg hp'
  have hw : (∀ g : H, c.project a (Subgroup.inclusion h g) = 1 → ρ g = 1) ∨
      (∀ g : H, c.project a (Subgroup.inclusion h g) = 1 →
        ρ g = signCast (c.total a (Subgroup.inclusion h g)) • (1 : End ℂ V)) := by
    rcases Inertia.transitive_sign (t := (c.top.comp (c.project a)).comp (Subgroup.inclusion h))
        hm (Sum.inl (0,0)) (c.block_fixed h) ht'
        (c.conjugate_pattern (Subgroup.inclusion h)) (c.realize_pair h ha he) hi hp hf
        (fun n => hk n.val n.property) with h₁|h₁
    · exact Or.inl fun g hg => h₁ ⟨g,hg⟩
    right
    intro g hg
    rw [← pattern_total]
    exact h₁ ⟨g,hg⟩
  have hu := smaller_image hm
  have hb₁ : 1 ≤ b := by omega
  have hd : (prices (orbitGram A) det).permanent ≤ (orbitGram A).permanent :=
    (perm_le_modulus (determinant_kernel_psd (hp.submatrix _))).trans
      (square_exterior_proved.2 a b ha _ (hp.submatrix _))
  rcases c.parity_alternatives h hs he with h₁|⟨ε,h₁⟩
  · subst H
    rcases hw with hw|hw
    · exact hf (c.bosonic_any hb ha' hb₁ hu ρ hi hw hp).2
    obtain ⟨σ,hσ,hσ'⟩ := c.exterior_descent ρ hi hw
    apply hf
    rw [hσ']
    exact small_action_bound ha hb₁ hu σ hσ hp _ (determinant_kernel_psd (hp.submatrix _)) hd
  subst H
  refine hf (c.tied_permanent hb ha' hb₁ hu ε ρ hi ?_ hp hd).2
  intro g hg
  rcases hw with hw|hw
  · exact hw g hg
  have heq := hw g hg
  change ρ g = signCast (c.total a (parityInclusion (c.tieSign a ε) g)) • _ at heq
  rwa [c.tied_even ε hg,map_one,one_smul] at heq

end Lieb.Components
