module

public import LiebMasterReductionLean.KernelPairs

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

theorem phases (hm : Minimal H) (ha : 2 ≤ a)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : Movers c.top) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hk : ∀ g : H, c.project a (Subgroup.inclusion h g) = 1 →
      c.pattern (Subgroup.inclusion h g) = 1 → ρ g = 1)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    (∀ g : H, c.project a (Subgroup.inclusion h g) = 1 → ρ g = 1) ∨
    (∀ g : H, c.project a (Subgroup.inclusion h g) = 1 →
      ρ g = signCast (c.total a (Subgroup.inclusion h g)) • (1 : Module.End ℂ V)) := by
  rcases Inertia.sign_restriction hm hi hp hf (c.movers h hs ht)
      (c.conjugate_pattern (Subgroup.inclusion h)) (c.realize_pair h ha he)
      (fun n => hk n.val n.property) with hb|hd
  · exact Or.inl fun g hg => hb ⟨g,hg⟩
  right
  intro g hg
  rw [← pattern_total]
  exact hd ⟨g,hg⟩

omit [NeZero b] [NeZero a] in
theorem smaller_image (hm : Minimal H) : UpperBelow (b*a + Fintype.card J) := by
  have he := hm.degree
  rwa [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he

end Components
end Lieb
