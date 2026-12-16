module
public import LiebMasterReductionLean.TwoOrbits

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {i j : Fin n}

/-- In a split into two orbits, a rigid image is already determined by the
permutation on the opposite orbit. This uses just the original comparison data. -/
theorem OrbitRestrictions.opposite (h : OrbitRestrictions H)
    (he : (orbit H i)ᶜ = orbit H j) (hr : RigidImage (orbitAction H i).range) :
    (orbitAction H j).ker ≤ (orbitAction H i).ker := by
  let r := (orbitAction H i).rangeRestrict
  let N := (orbitAction H i).ker ⊔ (outside H i).ker
  let π := QuotientGroup.mk' N
  have hk : r.ker ≤ π.ker := by
    rw [MonoidHom.ker_rangeRestrict,QuotientGroup.ker_mk']
    exact le_sup_left
  let f := MonoidHom.liftOfSurjective r (orbitAction H i).rangeRestrict_surjective ⟨π,hk⟩
  have hf : f.comp r = π := MonoidHom.liftOfRightInverse_comp ..
  have hsur : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
    exact ⟨r x,DFunLike.congr_fun hf x⟩
  have hh : ¬ IsCyclic (H ⧸ N) ∧ 6 ≤ Nat.card (H ⧸ N) := h.splits _
    ⟨i,mem_orbit_self i⟩ (by rw [he]; exact ⟨j,mem_orbit_self j⟩) (orbit_invariant H i)
  have hi := hr _ f hsur hh.1 hh.2
  intro g hg
  have hq : outside H i g = 1 := by
    apply Perm.ext
    intro k
    apply Subtype.ext
    have hj : k.val ∈ orbit H j := he ▸ k.property
    exact congrArg (Subtype.val : orbit H j → Fin n) (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) ⟨k.val,hj⟩)
  have hx : f (r g) = 1 := by
    rw [← MonoidHom.comp_apply,hf]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (show (outside H i).ker ≤ N from le_sup_right) (MonoidHom.mem_ker.mpr hq)
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (hi (hx.trans (map_one f).symm)))

theorem CoupledOrbits.opposite_quotient (hc : CoupledOrbits H) (h : OrbitRestrictions H)
    (he : (orbit H i)ᶜ = orbit H j) (hr : RigidImage (orbitAction H i).range) :
    ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
      q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict ∧
      ¬ Function.Injective q := by
  let r := (orbitAction H j).rangeRestrict
  let t := (orbitAction H i).rangeRestrict
  have hk : r.ker ≤ t.ker := by
    rw [MonoidHom.ker_rangeRestrict,MonoidHom.ker_rangeRestrict]
    exact h.opposite he hr
  let f := MonoidHom.liftOfSurjective r (orbitAction H j).rangeRestrict_surjective ⟨t,hk⟩
  have hf : f.comp r = t := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨f,?_,hf,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := (orbitAction H i).rangeRestrict_surjective z
    exact ⟨r x,DFunLike.congr_fun hf x⟩
  intro hi
  apply hc.distinct i j (by rw [← he]; exact disjoint_compl_right)
  rw [← MonoidHom.ker_rangeRestrict]
  change t.ker = _
  rw [← hf,MonoidHom.ker_comp_of_injective _ f hi,MonoidHom.ker_rangeRestrict]

theorem CoupledOrbits.split (hc : CoupledOrbits H) (hn : n < 15) :
    ∃ i j : Fin n, (orbit H i)ᶜ = orbit H j ∧ Fintype.card (orbit H i) ≤ 7 ∧
      Fintype.card (orbit H i) + Fintype.card (orbit H j) = n := by
  have hx := hc.intransitive
  unfold TransitiveLetters at hx
  push Not at hx
  obtain ⟨i,j,hij⟩ := hx
  have hd := complement_disjoint (show j ∉ orbit H i from fun h => by
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp h
    exact hij g hg)
  have hi := (hc.images i).1
  have hj := (hc.images j).1
  have eq : (orbit H i)ᶜ = orbit H j := by
    refine Set.Subset.antisymm ?_ (fun _ hx he => Set.disjoint_left.mp hd he hx)
    intro k hk
    by_contra hk'
    have hi' := complement_disjoint (show k ∉ orbit H i from hk)
    have hj' := complement_disjoint hk'
    have hsub : orbit H k ⊆ (orbit H i ∪ orbit H j)ᶜ :=
      fun _ hx he => Set.disjoint_left.mp (disjoint_sup_left.mpr ⟨hi',hj'⟩) he hx
    have hh := Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [Fintype.card_compl_set, Fintype.card_congr (Equiv.Set.union hd),Fintype.card_sum,
      Fintype.card_fin] at hh
    have := (hc.images k).1
    omega
  have hh := Fintype.card_compl_set (orbit H i)
  rw [← Nat.card_eq_fintype_card (α:=↥(orbit H i)ᶜ),eq,Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  have hm := disjoint_orbit_bound i j hd
  rw [Fintype.card_fin] at hm
  by_cases h : Fintype.card (orbit H i) ≤ 7
  · exact ⟨i,j,eq,h,by omega⟩
  exact ⟨j,i,by rw [← eq,compl_compl],by omega,by omega⟩

end Lieb.Reduction
