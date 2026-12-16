module

public import LiebMasterReductionLean.DirectSum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

/-- Two invariant parts of a simultaneous image. The subgroup may link
their actions arbitrarily. Neither coordinate need be faithful. -/
structure Components {b : ℕ} {J : Type} (G : Subgroup (Perm (Fin b ⊕ J))) where
  top : G →* Perm (Fin b)
  side : G →* Perm J
  together : ∀ g : G, g.val = Equiv.sumCongr (top g) (side g)

namespace Components
variable {a b : ℕ} {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

def act (g : G) (τ : Word a b) : Perm ((Fin b × Fin a) ⊕ J) :=
  Equiv.sumCongr (Equiv.prodShear (c.top g) τ) (c.side g)

theorem act_mul (g h : G) (τ υ : Word a b) :
    c.act g τ * c.act h υ = c.act (g*h) (fun i => τ (c.top h i) * υ i) := by
  apply Perm.ext
  rintro (x|j)
  · simp only [act, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl, map_mul]
    rfl
  · simp only [act, Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inr, map_mul]

def liftGroup (a : ℕ) : Subgroup (Perm ((Fin b × Fin a) ⊕ J)) where
  carrier := {f | ∃ (g : G) (τ : Word a b), f = c.act g τ}
  one_mem' := by
    refine ⟨1,fun _ => 1, ?_⟩
    unfold act
    rw [map_one, map_one]
    exact Perm.ext fun x => by cases x <;> rfl
  mul_mem' := by
    rintro _ _ ⟨g,τ,rfl⟩ ⟨h,υ,rfl⟩
    exact ⟨g*h,_,c.act_mul g h τ υ⟩
  inv_mem' := by
    rintro _ ⟨g,τ,rfl⟩
    refine ⟨g⁻¹,fun i => (τ ((c.top g)⁻¹ i))⁻¹, ?_⟩
    unfold act
    rw [map_inv, map_inv]
    exact Perm.ext fun x => by cases x <;> rfl

variable [NeZero a]

def coordinates (a : ℕ) [NeZero a] : G × Word a b ≃ c.liftGroup a :=
  Equiv.ofBijective (fun p => ⟨c.act p.1 p.2, p.1, p.2, rfl⟩) (by
    constructor
    · rintro ⟨g,τ⟩ ⟨h,υ⟩ he
      have e : c.act g τ = c.act h υ := congrArg Subtype.val he
      have e₁ : wreathEquiv (c.top g, τ) = wreathEquiv (c.top h, υ) :=
        Subtype.ext (Perm.ext fun x =>
          Sum.inl_injective (β := J) (Equiv.congr_fun e (Sum.inl x)))
      have e₂ : c.side g = c.side h :=
        Perm.ext fun j => Sum.inr_injective (α := Fin b × Fin a) (Equiv.congr_fun e (Sum.inr j))
      have et : c.top g = c.top h := congrArg Prod.fst (wreathEquiv.injective e₁)
      have eu : τ = υ := congrArg Prod.snd (wreathEquiv.injective e₁)
      refine Prod.ext (Subtype.ext ?_) eu
      change g.val = h.val
      rw [c.together g, c.together h, et, e₂]
    · rintro ⟨f,g,τ,rfl⟩
      exact ⟨(g,τ),rfl⟩)

theorem coord_mul (g h : G) (τ υ : Word a b) :
    c.coordinates a (g,τ) * c.coordinates a (h,υ) =
      c.coordinates a (g*h,fun i => τ (c.top h i) * υ i) :=
  Subtype.ext (c.act_mul g h τ υ)

def project (a : ℕ) [NeZero a] : c.liftGroup a →* G :=
  MonoidHom.mk' (fun f => ((c.coordinates a).symm f).1) (by
    intro f k
    obtain ⟨⟨g,τ⟩,rfl⟩ := (c.coordinates a).surjective f
    obtain ⟨⟨h,υ⟩,rfl⟩ := (c.coordinates a).surjective k
    simp only [coord_mul, Equiv.symm_apply_apply])

def packetAction (a : ℕ) [NeZero a] : c.liftGroup a →* wreath a b :=
  MonoidHom.mk' (fun f => wreathEquiv (c.top (c.project a f), ((c.coordinates a).symm f).2)) (by
    intro f k
    obtain ⟨⟨g,τ⟩,rfl⟩ := (c.coordinates a).surjective f
    obtain ⟨⟨h,υ⟩,rfl⟩ := (c.coordinates a).surjective k
    have hp (t : G) (w : Word a b) : c.project a (c.coordinates a (t,w)) = t :=
      congrArg Prod.fst ((c.coordinates a).symm_apply_apply (t,w))
    simp only [coord_mul, Equiv.symm_apply_apply, hp, map_mul]
    exact Subtype.ext (Perm.ext fun _ => rfl))

@[simp] theorem project_apply (g : G) (τ : Word a b) :
    c.project a (c.coordinates a (g,τ)) = g :=
  congrArg Prod.fst ((c.coordinates a).symm_apply_apply (g,τ))

@[simp] theorem packetAction_apply (g : G) (τ : Word a b) :
    c.packetAction a (c.coordinates a (g,τ)) = wreathEquiv (c.top g,τ) := by
  change wreathEquiv (c.top (c.project a _), ((c.coordinates a).symm
    (c.coordinates a (g,τ))).2) = _
  rw [project_apply, Equiv.symm_apply_apply]

end Components
end Lieb
