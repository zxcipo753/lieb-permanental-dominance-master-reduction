module

public import LiebMasterReductionLean.OrbitConstraints

/-!
# Restrictions on actual invariant subsets

The size and kernel tests below apply directly to subsets of the original
letters. They do not require a chosen product decomposition of the action.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

/-- Equal kernels on disjoint invariant parts let us remove them together. -/
theorem Minimal.distinct_kernels (h : Minimal H) (hb : SignedBlocks)
    {s t : Set I} (hn : s.Nonempty) (hd : Disjoint s t)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s)
    (ht : ∀ (g : H) k, g.val k ∈ t ↔ k ∈ t) :
    (action H s hs).ker ≠ (action H t ht).ker := by
  have : Nonempty s := hn.to_subtype
  let e := (Equiv.sumCongr (Equiv.Set.union hd).symm (Equiv.refl ↥(s ∪ t)ᶜ)).trans
    (Equiv.Set.sumCompl (s ∪ t))
  let r := action H (s ∪ t)ᶜ (fun g k => not_congr (or_congr (hs g k) (ht g k)))
  intro hk
  refine h.no_linked hb e (r := r) ?_ hk
  rintro g ((x|y)|z) <;> rfl

/-- A large invariant subset cannot have a semiregular image.
An element acting trivially on the subset may act freely elsewhere. -/
theorem Minimal.large_set_fixed_point (h : Minimal H) {s : Set I}
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) (hn : 11 ≤ Fintype.card s) :
    ∃ g : H, action H s hs g ≠ 1 ∧ ∃ i : s, action H s hs g i = i := by
  by_contra! hf
  let u := (Fintype.equivFin s).symm
  let e := (Equiv.sumCongr u (Equiv.refl ↥sᶜ)).trans (Equiv.Set.sumCompl s)
  let p := u.symm.permCongrHom.toMonoidHom.comp (action H s hs)
  let q := action H sᶜ (fun g k => not_congr (hs g k))
  have hp (g : H) (i) : u (p g i) = action H s hs g (u i) :=
    u.apply_symm_apply _
  refine h.no_large_semiregular hn e (p := p) (q := q) ?_ ?_
  · rintro g (i|j)
    · change g.val (u i) = (u (p g i) : I)
      rw [hp]
      rfl
    · rfl
  · intro g hg i hi
    apply hf g (fun h1 => hg (by rw [show p g = u.symm.permCongrHom (action H s hs g) from rfl, h1, map_one])) (u i)
    rw [← hp,hi]

/-- In particular a transitive abelian image has at most ten letters. -/
theorem Minimal.abelian_orbit_size (h : Minimal H) {s : Set I}
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s)
    (htrans : ∀ i j : s, ∃ g : H, action H s hs g i = j)
    (hcomm : ∀ g k : H, Commute (action H s hs g) (action H s hs k)) :
    Fintype.card s ≤ 10 := by
  by_contra! hn
  obtain ⟨g,hg,i,hi⟩ := h.large_set_fixed_point hs hn
  apply hg
  apply Perm.ext
  intro j
  obtain ⟨k,rfl⟩ := htrans i j
  change (action H s hs g * action H s hs k) i = action H s hs k i
  rw [(hcomm g k).eq,Perm.mul_apply,hi]

end Lieb.Reduction
