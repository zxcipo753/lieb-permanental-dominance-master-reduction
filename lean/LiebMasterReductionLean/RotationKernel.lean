module

public import LiebMasterReductionLean.RotationPairs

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

theorem rotation_killed (d : Cell.Model a) (hb : 2 ≤ b) (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    {z : Fin b → Fin 3} {g : H} (hg : Subgroup.inclusion h g = c.baseWord a (d.rot ∘ z)) :
    ρ g = 1 := by
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr hb
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin b)
  let x : Fin b → Fin 3 := fun k => if k = i then 0 else z k
  let y : Fin b → Fin 3 := fun k => if k = i then z k else 0
  obtain ⟨u,hu⟩ := c.make_even h he (τ:=d.rot ∘ x) (fun k => d.pos (x k))
  obtain ⟨v,hv⟩ := c.make_even h he (τ:=d.rot ∘ y) (fun k => d.pos (y k))
  have e : g = u*v := by
    apply Subgroup.inclusion_injective h
    rw [hg,map_mul,hu,hv,← map_mul]
    apply congrArg _
    funext k
    by_cases hk : k = i <;> simp [hk,x,y,d.zero]
  rw [e,map_mul,c.rotation_off h d he hm hi hp hf i (by simp [x]) hu,
    c.rotation_off h d he hm hi hp hf j (by simp [y,hij.symm]) hv,one_mul]

theorem alternating_killed (ha : a = 3 ∨ a = 4) (hb : 2 ≤ b) (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (hm : Minimal H) (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (g : H) (hg : c.project a (Subgroup.inclusion h g) = 1)
    (hk : c.pattern (Subgroup.inclusion h g) = 1) : ρ g = 1 := by
  obtain ⟨d⟩ := Cell.model ha
  obtain ⟨⟨u,τ⟩,hu⟩ := (c.coordinates a).surjective (Subgroup.inclusion h g)
  rw [← hu,project_apply] at hg
  subst u
  have ht (i : Fin b) : τ i ∈ alternatingGroup (Fin a) := by
    change Perm.sign (τ i) = 1
    rw [← pattern_apply c (1:G) τ i,hu,hk]
    rfl
  let n : c.supported h (alternatingGroup (Fin a)) := ⟨g,τ,ht,hu.symm⟩
  obtain ⟨k,z,hk',heq⟩ := c.rotation_rep h d he hm hi hp hf n
  exact heq.trans (c.rotation_killed h d hb he hm hi hp hf hk')

end Components
end Lieb
