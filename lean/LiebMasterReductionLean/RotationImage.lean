module

public import LiebMasterReductionLean.BaseCommutator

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

theorem rotation_rep (d : Cell.Model a) (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (n : c.supported h (alternatingGroup (Fin a))) :
    ∃ (g : H) (z : Fin b → Fin 3), Subgroup.inclusion h g = c.baseWord a (d.rot ∘ z) ∧
      ρ n.val = ρ g := by
  obtain ⟨τ,ht,hg⟩ := n.property
  choose z υ hv hw using fun i => d.split (τ i) (ht i)
  obtain ⟨g,hg'⟩ := c.make_even h he (τ:=d.rot ∘ z) (fun i => d.pos (z i))
  obtain ⟨k,hk⟩ := c.make_even h he (τ:=υ) (fun i => (hv i).1)
  have hn : n.val = g*k := by
    apply Subgroup.inclusion_injective h
    rw [hg,map_mul,hg',hk,← map_mul]
    exact congrArg _ (funext hw)
  refine ⟨g,z,hg',?_⟩
  rw [hn,map_mul,c.shift_killed h d he hm hi hp hf hv hk,mul_one]

theorem rotation_image (d : Cell.Model a) (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    ∀ n m : c.supported h (alternatingGroup (Fin a)), ρ ((n*m : c.supported h (alternatingGroup (Fin a))).val) =
      ρ ((m*n : c.supported h (alternatingGroup (Fin a))).val) := by
  intro n m
  obtain ⟨g,z,hg,hn⟩ := c.rotation_rep h d he hm hi hp hf n
  obtain ⟨k,w,hk,hm'⟩ := c.rotation_rep h d he hm hi hp hf m
  have heq : g*k = k*g := by
    apply Subgroup.inclusion_injective h
    rw [map_mul,map_mul,hg,hk,← map_mul,← map_mul]
    exact congrArg _ (funext fun i => d.commute (z i) (w i))
  rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,hn,hm',← map_mul,heq,map_mul]

end Components
end Lieb
