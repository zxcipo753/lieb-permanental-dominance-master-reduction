module
public import LiebMasterReductionLean.LargePartner

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable [DecidableEq I] [Nonempty I] {i j : I}

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem complement_disjoint {x y : I} (h : y ∉ orbit H x) :
    Disjoint (orbit H x) (orbit H y) :=
  Set.disjoint_left.mpr fun _ hx hy => h (mem_orbit_trans (mem_orbit_symm.mp hy) hx)

theorem Minimal.two_orbits (h : Minimal H) (hb : SignedBlocks)
    (hn : Fintype.card I ≤ 16) (hd : Disjoint (orbit H i) (orbit H j)) :
    (orbit H i)ᶜ = orbit H j ∧
    Fintype.card (orbit H i) + Fintype.card (orbit H j) = Fintype.card I ∧
    7 ≤ Fintype.card (orbit H i) ∧ 7 ≤ Fintype.card (orbit H j) := by
  have size (x y : I) (hx : Disjoint (orbit H x) (orbit H y)) :
      7 ≤ Fintype.card (orbit H x) := by
    by_contra! he
    obtain ⟨z,hz,hl,_⟩ := h.small_partner hb x
      ⟨y,fun hy => Set.disjoint_left.mp hx hy (mem_orbit_self y)⟩ (by omega)
    have := disjoint_orbit_bound x z hz
    have := h.profile.size x
    omega
  have hi := size i j hd
  have hj := size j i hd.symm
  have eq : (orbit H i)ᶜ = orbit H j := by
    refine Set.Subset.antisymm ?_ (fun _ hx he => Set.disjoint_left.mp hd he hx)
    intro k hk
    by_contra hk'
    have hi' := complement_disjoint (show k ∉ orbit H i from hk)
    have hj' := complement_disjoint hk'
    have hsub : orbit H k ⊆ (orbit H i ∪ orbit H j)ᶜ :=
      fun _ hx he => Set.disjoint_left.mp (disjoint_sup_left.mpr ⟨hi',hj'⟩) he hx
    have hh := Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    rw [Fintype.card_compl_set, Fintype.card_congr (Equiv.Set.union hd),Fintype.card_sum] at hh
    have := h.profile.size k
    omega
  have hc := Fintype.card_compl_set (orbit H i)
  rw [← Nat.card_eq_fintype_card (α:=↥(orbit H i)ᶜ),eq,Nat.card_eq_fintype_card] at hc
  have := disjoint_orbit_bound i j hd
  exact ⟨eq,by omega,hi,hj⟩

theorem Minimal.two_rigid (h : Minimal H) (hb : SignedBlocks)
    (hd : Disjoint (orbit H i) (orbit H j)) (he : (orbit H i)ᶜ = orbit H j)
    (hr : RigidImage (orbitAction H i).range) (hs : RigidImage (orbitAction H j).range) :
    False := by
  have aux (x y : I) (hf : (orbit H x)ᶜ = orbit H y) (hr' : RigidImage (orbitAction H x).range) :
      (orbitAction H y).ker ≤ (orbitAction H x).ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply h.rigid_support x (by rw [hf]; exact ⟨y,mem_orbit_self y⟩) hr'
    intro k hk
    exact congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg)
      (⟨k,hf ▸ (show k ∈ (orbit H x)ᶜ from hk)⟩ : orbit H y))
  exact h.distinct_kernels hb ⟨i,mem_orbit_self i⟩ hd (orbit_invariant H i) (orbit_invariant H j)
    (le_antisymm (aux j i (by rw [← he,compl_compl]) hs) (aux i j he hr))

omit [DecidableEq I] [Nonempty I] in
theorem prime_rigid (i : I) (hp : (Nat.card (orbit H i)).Prime) :
    RigidImage (orbitAction H i).range := by
  have : IsPretransitive (orbitAction H i).range (orbit H i) := ⟨orbit_transitive H i⟩
  intro Q _ _ f hf hq _
  exact prime_quotient_injective hp f hf hq

theorem Minimal.transitive_below_fifteen (h : Minimal H) (hb : SignedBlocks)
    (hn : Fintype.card I < 15) : ∀ x y : I, ∃ g : H, g.val x = y := by
  intro i j
  by_contra hx
  have hd := complement_disjoint (show j ∉ orbit H i from mt mem_orbit_iff.mp hx)
  obtain ⟨he,hh,hi,hj⟩ := h.two_orbits hb (by omega) hd
  apply h.two_rigid hb hd he
  · apply prime_rigid
    rw [Nat.card_eq_fintype_card,show Fintype.card (orbit H i) = 7 by omega]
    decide
  apply prime_rigid
  rw [Nat.card_eq_fintype_card,show Fintype.card (orbit H j) = 7 by omega]
  decide

end Lieb.Reduction
