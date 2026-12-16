module

public import LiebMasterReductionLean.Spherical

/-!
# Dominance from a two-part Young subgroup

A nonzero average of the character on a two-part Young subgroup
suffices. This criterion uses the subgroup directly and requires no
choice of a Specht model.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def transport (e : I ⊕ J ≃ D) : Perm (I ⊕ J) ≃* (⊤ : Subgroup (Perm D)) :=
  e.permCongrHom.trans Subgroup.topEquiv.symm

def inclusion (e : I ⊕ J ≃ D) : young I J →* (⊤ : Subgroup (Perm D)) :=
  (transport e).toMonoidHom.comp (young I J).subtype

theorem symmetric {ρ : Representation ℂ (⊤ : Subgroup (Perm D)) V}
    (hi : ρ.IsIrreducible) (e : I ⊕ J ≃ D)
    (hn : (∑ k, ρ.character (inclusion e k)) ≠ 0)
    {A : Matrix D D ℂ} (hp : A.PosSemidef) :
    immanant ρ.character A ≤ A.permanent := by
  let r := transport e
  let p := inclusion e
  let f := spherical ρ p
  have hn' : f 1 ≠ 0 := by simpa [f,spherical,p] using hn
  have hf : Positive (fun g => f (r g)) :=
    Positive.pull (spherical_pos ρ p) r.toMonoidHom
  have hc (a b : young I J) (g : Perm (I ⊕ J)) : f (r (a.val*g*b.val)) = f (r g) := by
    rw [map_mul,map_mul]
    exact invariant ρ p a b (r g)
  apply average_bound ρ p hi hn'
  intro u
  let z := e.trans u.val
  have hh := compare hp z hf hc
  rw [map_one] at hh
  refine le_trans (le_of_eq ?_) hh
  symm
  apply Fintype.sum_equiv (transport z).toEquiv
  intro g
  change f (r g) * _ = f (u⁻¹ * transport z g * u) * term A (z.permCongr g)
  have he : u⁻¹ * transport z g * u = r g := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    change u.val⁻¹ ((z.permCongr g) (u.val x)) = e.permCongr g x
    simp [z]
  rw [he,← term_reindex A z (z.permCongr g)]
  rw [← Equiv.permCongr_symm,z.permCongr.symm_apply_apply]

def Vanishing (H : Subgroup (Perm D)) (χ : H → ℂ) : Prop :=
  ∀ (h : H = ⊤) (I J : Type) [Fintype I] [Fintype J] (e : I ⊕ J ≃ D),
    ∑ k, χ (Subgroup.inclusion h.ge (inclusion e k)) = 0

theorem vanishing {H : Subgroup (Perm D)} {ρ : Representation ℂ H V} (hi : ρ.IsIrreducible)
    {A : Matrix D D ℂ} (hp : A.PosSemidef) (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    Vanishing H ρ.character := by
  intro he
  subst H
  intro I J _ _ e
  by_contra hn
  exact hf (symmetric hi e hn hp)

end Lieb.Reduction.Crossing
