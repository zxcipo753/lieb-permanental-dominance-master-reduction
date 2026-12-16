module

public import LiebMasterReductionLean.RegularNormal
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Solvable

/-!
# Primitive solvable actions

The final nontrivial derived subgroup acts regularly. The point stabilizer
and the commutator kernel force every abelian transitive normal subgroup
into the kernel of a failing representation.
-/

@[expose] public section
noncomputable section
open Equiv MulAction Matrix Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem last_derived {G : Type} [Group G] [Nontrivial G] (hs : Group.IsSolvable G) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N := by
  obtain ⟨m,hm⟩ := hs.solvable
  induction m with
  | zero => exact False.elim (top_ne_bot hm)
  | succ m ih =>
    by_cases he : Subgroup.derivedSeries G m = ⊥
    · exact ih he
    exact ⟨_,Subgroup.derivedSeries_normal G m,he,Subgroup.commutator_self_eq_bot_iff.mp hm⟩

omit [Fintype I] [DecidableEq I] in
theorem transitive_abelian_regular (N : Subgroup H) (ha : IsMulCommutative N) (i : I)
    (ht : ∀ j : I, ∃ x : N, x.val.val i = j) :
    Function.Bijective fun g : N => g.val.val i := by
  refine ⟨?_,ht⟩
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨g,rfl⟩ := ht j
  change (x*g).val.val i = (y*g).val.val i
  rw [isMulCommutative_iff.mp ha x g,isMulCommutative_iff.mp ha y g]
  exact congrArg g.val.val h

omit [Fintype I] [DecidableEq I] in
theorem solvable_regular [Nonempty I] [Nontrivial H]
    (hq : IsQuasiPreprimitive H I) (hs : Group.IsSolvable H) :
    RegularNormal H := by
  obtain ⟨N,hN,hn,ha⟩ := last_derived hs
  have hx : fixedPoints N I ≠ Set.univ := by
    intro he
    apply hn
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Perm.ext
    intro j
    have hj : j ∈ fixedPoints N I := he.symm ▸ Set.mem_univ _
    exact mem_fixedPoints.mp hj ⟨g,hg⟩
  have := hq.isPretransitive_of_normal hx
  let i := Classical.arbitrary I
  exact ⟨N,hN,i,transitive_abelian_regular N ha i (fun j => exists_smul_eq N i j)⟩

theorem Minimal.solvable_orbit (h : Minimal H) (i : I)
    (hq : IsQuasiPreprimitive (orbitAction H i).range (orbit H i))
    (hs : Group.IsSolvable (orbitAction H i).range) :
    Fintype.card (orbit H i) ≤ 26 := by
  have : Nonempty (orbit H i) := ⟨⟨i,mem_orbit_self i⟩⟩
  have : Nontrivial (orbitAction H i).range := by
    rcases subsingleton_or_nontrivial (orbitAction H i).range with h'|h'
    · exact (h.orbit_nonabelian i (isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _)).elim
    exact h'
  exact h.regular_orbit_bound i (solvable_regular hq hs)

theorem Minimal.kills_translations (h : Minimal H) (N : Subgroup H) [N.Normal]
    (ha : IsMulCommutative N) (i : I) (ht : ∀ j : I, ∃ x : N, x.val.val i = j)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} (hi : ρ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) : N ≤ ρ.ker := by
  have : Nonempty I := ⟨i⟩
  have hn := transitive_abelian_regular N ha i ht
  let e := Equiv.ofBijective _ hn
  let t (g : H) := e.symm (g.val i)
  have he (g : H) : (t g).val.val i = g.val i := e.apply_symm_apply _
  have h₁ (g k : H) : t (g*k) = MulAut.conjNormal g (t k) * t g := by
    apply hn.1
    change (t (g*k)).val.val i = (g.val ((t k).val.val (g.val⁻¹ ((t g).val.val i))))
    rw [he,he,show g.val⁻¹ (g.val i) = i from g.val.symm_apply_apply i,he]
    rfl
  obtain ⟨ξ,hξ,hg⟩ := Inertia.abelian_scalar h hi hp hf (isMulCommutative_iff.mp ha)
  have h₀ : t 1 = 1 := hn.1 (he 1)
  let f : H →* ℂ :=
    { toFun := fun g => ξ (t g)
      map_one' := by rw [h₀,map_one]
      map_mul' := by intro g k; rw [h₁,map_mul,hg,mul_comm] }
  have hk : f.ker = ⊤ := by
    apply h.normal_over_stabilizer i
    intro g hgi
    change ξ (t g) = 1
    rw [show t g = 1 from hn.1 ((he g).trans (MulAction.mem_stabilizer_iff.mp hgi)),map_one]
  intro g hgn
  have hz : ξ (t g) = 1 := MonoidHom.mem_ker.mp (show g ∈ f.ker from hk.symm ▸ Subgroup.mem_top _)
  rw [show t g = ⟨g,hgn⟩ from hn.1 (he g)] at hz
  change ρ (⟨g,hgn⟩ : N).val = 1
  rw [hξ,hz,one_smul]

end Lieb.Reduction
