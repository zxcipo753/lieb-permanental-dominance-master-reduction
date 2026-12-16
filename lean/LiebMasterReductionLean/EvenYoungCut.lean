module

public import LiebMasterReductionLean.EvenCut
public import LiebMasterReductionLean.GiantLines

/-!
# Two-color comparisons for the alternating group

Transport the even cut bound through every conjugate of a Young subgroup.
A character visible on a coloring with at most two colors has nonzero
average on such a subgroup, so the Schur average applies.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Crossing

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : Matrix D D ℂ}

def evenInclusion (e : I ⊕ J ≃ D) : evenYoung I J →* alternatingGroup D :=
  e.altCongrHom.toMonoidHom.comp (evenYoung I J).subtype

theorem alternating {ρ : Representation ℂ (alternatingGroup D) V}
    (hi : ρ.IsIrreducible) (e : I ⊕ J ≃ D)
    (hn : (∑ k, ρ.character (evenInclusion e k)) ≠ 0)
    (hp : A.PosSemidef) (hd : 5 ≤ Fintype.card D) (hr : 2*A.rank < Fintype.card D) :
    immanant ρ.character A ≤ A.permanent := by
  let r := e.altCongrHom
  let p := evenInclusion e
  let f := spherical ρ p
  have hn' : f 1 ≠ 0 := by simpa [f,spherical,p] using hn
  have hf : Positive (fun g => f (r g)) :=
    Positive.pull (spherical_pos ρ p) r.toMonoidHom
  have hc (a b : evenYoung I J) (g : alternatingGroup (I ⊕ J)) :
      f (r (a.val*g*b.val)) = f (r g) := by
    rw [map_mul,map_mul]
    exact invariant ρ p a b (r g)
  unfold immanant
  convert average_bound ρ p hi hn' (fun g => term A g.val) A.permanent ?_ using 1
  · congr 5
    exact Subsingleton.elim _ _
  intro u
  let z := e.trans u.val
  have hh := even_compare hp hd hr z hf hc
  rw [map_one] at hh
  refine le_trans (le_of_eq ?_) hh
  symm
  apply Fintype.sum_equiv z.altCongrHom.toEquiv
  intro g
  change f (r g) * _ = f (u⁻¹ * z.altCongrHom g * u) * term A (z.permCongr g.val)
  have he : u⁻¹ * z.altCongrHom g * u = r g := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    change u.val⁻¹ ((z.permCongr g.val) (u.val x)) = e.permCongr g.val x
    simp [z]
  rw [he,← term_reindex A z (z.permCongr g.val)]
  rw [← Equiv.permCongr_symm,z.permCongr.symm_apply_apply]

theorem giant_rank {H : Subgroup (Perm D)} {ρ : Representation ℂ H V}
    (hi : ρ.IsIrreducible) (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) (hd : 5 ≤ Fintype.card D)
    (ha : alternatingGroup D ≤ H) : 3 ≤ A.rank := by
  have : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases giant_dichotomy ha with rfl|ht
  · by_contra! hr
    obtain ⟨c,hc⟩ := visible hp hf
    obtain ⟨I,J,_,_,e,he⟩ := young_preserves (by omega) c
    apply hf
    refine alternating hi e (hc _ (evenInclusion e) ?_) hp hd (by omega)
    intro k i
    exact he ⟨k.val.val,k.property⟩ i
  exact rank_bound hi hp hf ht

end Lieb.Reduction.Crossing
