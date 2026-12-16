module

public import LiebMasterReductionLean.OrbitGeneration

/-!
# Sign characters on a transitive set of blocks

An invariant character of the even sign patterns defines a character on
the acting group by comparing a block with its translate. This character
vanishes on a letter stabilizer, so normal generation forces it to be trivial.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Module MulAction
open scoped Classical ComplexOrder
namespace Lieb.Inertia
open Reduction SignCode

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {N : Subgroup H} [N.Normal] {b : ℕ} [NeZero b]
    {t : H →* Perm (Fin b)} {s : N →* Bits b}

theorem even_vanish (hm : Minimal H) (i : I) (ht : ∀ g : H, g.val i = i → t g 0 = 0)
    (hu : ∀ j, ∃ g, t g 0 = j) (hc : Compatible t s)
    (hl : ∀ a b, ∃ n, s n = pair a b) {ξ : N →* ℂ}
    (hv : ∀ g : H, ∀ n : N, ξ (MulAut.conjNormal g n) = ξ n)
    (hk : ∀ n, s n = 1 → ξ n = 1)
    (n : N) (hn : ∏ j, s n j = 1) : ξ n = 1 := by
  choose r hr using hl
  have he {x y : N} (h : s x = s y) : ξ x = ξ y := by
    have h₁ := hk (x*y⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])
    rw [← inv_mul_cancel_right x y,map_mul,h₁,one_mul]
  have h₁ (g : H) (a b : Fin _) :
      s (MulAut.conjNormal g (r a b)) = pair (t g a) (t g b) := by
    funext j
    obtain ⟨k,rfl⟩ := (t g).surjective j
    rw [hc,hr,permute]
  let f : H →* ℂ :=
    { toFun := fun g => ξ (r (t g 0) 0)
      map_one' := hk _ (by rw [hr,map_one,Perm.one_apply,pair_self])
      map_mul' := by
        intro g k
        rw [← hv g (r (t k 0) 0),← map_mul ξ]
        apply he
        rw [map_mul s,h₁,hr,hr,map_mul t,Perm.mul_apply]
        rw [mul_comm,show pair (t g 0) 0 = pair 0 (t g 0) from mul_comm _ _,chain] }
  have hz : f.ker = ⊤ := by
    apply hm.normal_over_stabilizer i
    intro g hg
    apply MonoidHom.mem_ker.mpr
    change ξ (r (t g 0) 0) = 1
    apply hk
    rw [hr,ht g (MulAction.mem_stabilizer_iff.mp hg),pair_self]
  have hp (j) : pair j 0 ∈ ξ.ker.map s := by
    obtain ⟨g,rfl⟩ := hu j
    refine Subgroup.mem_map.mpr ⟨r (t g 0) 0,?_,hr _ _⟩
    exact MonoidHom.mem_ker.mpr (show f g = 1 from
      MonoidHom.mem_ker.mp (hz.symm ▸ Subgroup.mem_top g))
  obtain ⟨m,hm',hm''⟩ := Subgroup.mem_map.mp (generate _ 0 hp hn)
  exact (he hm''.symm).trans (MonoidHom.mem_ker.mp hm')

theorem transitive_sign (hm : Minimal H) (i : I) (ht : ∀ g : H, g.val i = i → t g 0 = 0)
    (hu : ∀ j, ∃ g, t g 0 = j) (hc : Compatible t s)
    (hl : ∀ a b, ∃ n, s n = pair a b)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent)
    (hk : ∀ n : N, s n = 1 → ρ n.val = 1) :
    (∀ n : N, ρ n.val = 1) ∨
      (∀ n : N, ρ n.val = signCast (∏ i, s n i) • (1 : End ℂ V)) := by
  have : Nonempty I := ⟨i⟩
  have : Nontrivial V := irreducible_nontrivial hi
  have hc' (n m : N) : ρ (↑(n*m : N)) = ρ (↑(m*n : N)) :=
    SignCode.factors (m:=n*m) (n:=m*n) (ρ:=restricted ρ N) (s:=s) hk (by rw [map_mul,map_mul,mul_comm])
  obtain ⟨ξ,hξ,hg⟩ := commuting_scalar hm hi hp hf hc'
  have hv (n : N) (he : s n = 1) : ξ n = 1 := by
    apply scalar_injective (V:=V)
    rw [← hξ,hk n he,one_smul]
  rcases choices (even_vanish hm i ht hu hc hl hg hv) with h|h
  · exact Or.inl fun n => by rw [hξ,h,one_smul]
  exact Or.inr fun n => by rw [hξ,h]

end Lieb.Inertia
