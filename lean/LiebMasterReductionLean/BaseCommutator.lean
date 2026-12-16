module

public import LiebMasterReductionLean.SupportedBase

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

variable {U : Subgroup (Perm (Fin a))}

variable [Fintype J] [DecidableEq J] [NeZero b] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V} {A : Joint a b J}

theorem base_commutator [U.Normal] (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hc : ∀ n m : c.supported h U, ρ (↑(n*m : c.supported h U)) = ρ (↑(m*n : c.supported h U)))
    (τ υ : Word a b) (ht : ∏ i, Perm.sign (τ i) = 1)
    (hu : ∀ i, Cell.even (υ i)) (hv : ∀ i, υ i ∈ U)
    {g : H} (hg : Subgroup.inclusion h g = c.baseWord a (τ * υ * τ⁻¹ * υ⁻¹)) : ρ g = 1 := by
  obtain ⟨k,hk⟩ := c.make_word h he ht
  obtain ⟨w,hw⟩ := c.make_even h he hu
  let n : c.supported h U := ⟨w,υ,hv,hw⟩
  have heq : g = k*n.val*k⁻¹*n.val⁻¹ := by
    apply Subgroup.inclusion_injective h
    change Subgroup.inclusion h g = Subgroup.inclusion h (k*w*k⁻¹*w⁻¹)
    rw [hg,map_mul,map_mul,map_mul,map_inv,map_inv,map_mul,map_mul,map_mul,map_inv,map_inv,hk,hw]
  obtain ⟨ξ,hξ,hg'⟩ := Inertia.commuting_scalar hm hi hp hf hc
  rw [heq]
  change ρ (↑(MulAut.conjNormal k n * n⁻¹ : c.supported h U)) = 1
  rw [hξ,map_mul,hg',← map_mul,mul_inv_cancel,map_one,one_smul]

theorem shift_killed (d : Cell.Model a) (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    {τ : Word a b} (ht : ∀ i, Cell.shift (τ i))
    {g : H} (hg : Subgroup.inclusion h g = c.baseWord a τ) : ρ g = 1 := by
  choose υ hu hυ using fun i => d.moved (τ i) (ht i)
  have hs := c.supported_ab h (U:=Cell.shifts d) d.abelian
  refine c.base_commutator h (U:=Cell.shifts d) he hm hi hp hf
    (fun n m => by rw [hs n m]) (fun _ => d.rot 1) υ
    (Finset.prod_eq_one fun _ _ => d.pos _) (fun i => (hu i).1) hu ?_
  exact hg.trans (congrArg _ (funext fun i => (hυ i).symm))

end Components
end Lieb
