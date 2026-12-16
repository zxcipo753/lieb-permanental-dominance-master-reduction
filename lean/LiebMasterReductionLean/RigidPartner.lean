module
public import LiebMasterReductionLean.PrimeBlocks

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable [DecidableEq I] [Nonempty I] {i j : I}

theorem Minimal.rigid_support (h : Minimal H) (i : I) (hc : (orbit H i)ᶜ.Nonempty)
    (hr : RigidImage (orbitAction H i).range) (g : H)
    (hg : ∀ j ∉ orbit H i, g.val j = j) : orbitAction H i g = 1 := by
  let r := (orbitAction H i).rangeRestrict
  let s := (orbit H i)
  let hs := orbit_invariant H i
  let N := (orbitAction H i).ker ⊔ (outside H i).ker
  let π := QuotientGroup.mk' N
  have he : r.ker ≤ π.ker := by
    rw [MonoidHom.ker_rangeRestrict,QuotientGroup.ker_mk']
    exact le_sup_left
  let f := MonoidHom.liftOfSurjective r (orbitAction H i).rangeRestrict_surjective ⟨π,he⟩
  have hf : f.comp r = π := MonoidHom.liftOfRightInverse_comp ..
  have hsur : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
    exact ⟨r x,DFunLike.congr_fun hf x⟩
  have hn : s.Nonempty := ⟨i,mem_orbit_self i⟩
  have hq : ¬ IsCyclic (H ⧸ N) := h.noncyclic_part hn hc hs
  have hi := hr _ f hsur hq (quotient_size hq (h.no_klein_part hn hc hs))
  have hx : f (r g) = 1 := by
    rw [← MonoidHom.comp_apply,hf]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (show (outside H i).ker ≤ N from le_sup_right)
      (MonoidHom.mem_ker.mpr (Perm.ext fun j => Subtype.ext (hg j.val j.property)))
  exact congrArg Subtype.val (hi (hx.trans (map_one f).symm))

theorem Minimal.rigid_partner (h : Minimal H) (hb : SignedBlocks) (i : I)
    (hc : (orbit H i)ᶜ.Nonempty) (hr : RigidImage (orbitAction H i).range)
    (hs : NoCommutingNormals (orbitAction H i).range) :
    ∃ j, Disjoint (orbit H i) (orbit H j) ∧
      ∃ q : (orbitAction H j).range →* (orbitAction H i).range, Function.Surjective q ∧
        q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict ∧
        ¬ Function.Injective q := by
  have : Nontrivial (orbitAction H i).range := by
    rcases subsingleton_or_nontrivial (orbitAction H i).range with h'|h'
    · exact (h.orbit_nonabelian i (isMulCommutative_iff.mpr fun _ _ => Subsingleton.elim _ _)).elim
    exact h'
  obtain ⟨j,hd,q,hq,he⟩ := factor_complement (orbit_invariant H i)
    (orbitAction H i).rangeRestrict (orbitAction H i).rangeRestrict_surjective hs
    (fun g hg => Subtype.ext (h.rigid_support i hc hr g hg))
  refine ⟨j,hd,q,hq,he,?_⟩
  intro hi
  apply h.distinct_kernels hb ⟨i,mem_orbit_self i⟩ hd (orbit_invariant H i) (orbit_invariant H j)
  change (orbitAction H i).ker = (orbitAction H j).ker
  rw [← MonoidHom.ker_rangeRestrict,← he,MonoidHom.ker_comp_of_injective _ q hi,
    MonoidHom.ker_rangeRestrict]

omit [Nonempty I] in
theorem Minimal.no_linked_prime_pairs (h : Minimal H) (hb : SignedBlocks)
    (hd : Disjoint (orbit H i) (orbit H j)) (hs : NoCommutingNormals (orbitAction H i).range)
    (q : (orbitAction H j).range →* (orbitAction H i).range)
    (he : q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict)
    (hp : p.Prime) (u : orbit H j ≃ Fin p × Fin 2) (r : H →* Perm (Fin p))
    (hu : ∀ g k, (u (orbitAction H j g k)).1 = r g (u k).1) : False := by
  let f := (orbitAction H i).rangeRestrict
  have hf := (orbitAction H i).rangeRestrict_surjective
  have hk : r.ker ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff]
    have hn := Subgroup.Normal.map (H:=r.ker) inferInstance f hf
    apply or_self_iff.mp
    apply hs _ _ hn hn
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb',rfl⟩
    have hv (x : H) (hx : x ∈ r.ker) (k : orbit H j) :
        (u (orbitAction H j x k)).1 = (u k).1 := by rw [hu,MonoidHom.mem_ker.mp hx]; rfl
    have hc : Commute ((orbitAction H j).rangeRestrict a) ((orbitAction H j).rangeRestrict b) :=
      Subtype.ext (pair_commuting u (hv a ha) (hv b hb')).eq
    change Commute ((orbitAction H i).rangeRestrict a) ((orbitAction H i).rangeRestrict b)
    rw [← he]
    exact hc.map q
  have hk' : r.rangeRestrict.ker ≤ f.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let v := MonoidHom.liftOfSurjective r.rangeRestrict r.rangeRestrict_surjective ⟨f,hk'⟩
  have hv : v.comp r.rangeRestrict = f := MonoidHom.liftOfRightInverse_comp ..
  have ht : Function.Surjective v := by
    intro y
    obtain ⟨g,rfl⟩ := hf y
    exact ⟨r.rangeRestrict g,DFunLike.congr_fun hv g⟩
  have : IsPretransitive r.range (Fin p) := ⟨fun x y => by
    obtain ⟨g,hg⟩ := blocks_transitive hu x y
    exact ⟨r.rangeRestrict g,hg⟩⟩
  have hi := prime_quotient_injective (by rwa [Nat.card_fin] : (Nat.card (Fin p)).Prime) v ht
    (fun _ => h.orbit_nonabelian i inferInstance)
  apply h.distinct_covers hd (SquareCover.single hb _) (SquareCover.pairs hp.pos hu)
  rw [← MonoidHom.ker_rangeRestrict]
  change f.ker = r.ker
  rw [← hv,MonoidHom.ker_comp_of_injective _ v hi,MonoidHom.ker_rangeRestrict]

end Lieb.Reduction
