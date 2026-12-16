module

public import LiebMasterReductionLean.Minimal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Reduction
variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem vector_tiny {A : Matrix I I ℂ} (hp : A.PosSemidef) (T : Subgroup (Perm I))
    (hc : Fintype.card I ≤ 2) : VectorAt T A := by
  rcases hc.eq_or_lt with h|h
  · let e := (Fintype.equivFinOfCardEq h).symm
    apply vector_modulus hp T
    rw [← perm_reindex _ e,← perm_reindex A e]
    exact (two_modulus_diag (hp.submatrix e)).le
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact vector_single hp T

theorem Minimal.no_vector_set (h : Minimal H) (s : Set I) (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s)
    (hv : ∀ A : Matrix s s ℂ, A.PosSemidef → VectorAt (action H s hs).range A) :
    False := by
  apply h.failure
  intro W _ _ _ σ _ A hp
  exact delete_set h.degree hn hs σ hp (hv _ (hp.submatrix _))

theorem Minimal.set_size (h : Minimal H) (s : Set I) (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) : 3 ≤ Fintype.card s := by
  by_contra! he
  exact h.no_vector_set s hn hs (fun _ hp => vector_tiny hp _ (by omega))

theorem Minimal.set_nontrivial (h : Minimal H) (s : Set I) (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) : ¬ Subsingleton s := by
  intro ht
  exact (by decide : ¬ (3:ℕ) ≤ 1) ((h.set_size s hn hs).trans
    (Fintype.card_le_one_iff_subsingleton.mpr ht))

theorem Minimal.moved (h : Minimal H) (i : I) : ∃ g : H, g.val i ≠ i := by
  by_contra! he
  have hh (g : H) (k : I) : g.val k ∈ ({i} : Set I) ↔ k ∈ ({i} : Set I) := by
    change g.val k = i ↔ k = i
    exact ⟨fun h => g.val.injective (h.trans (he g).symm),fun h => h.symm ▸ he g⟩
  exact h.set_nontrivial {i} (Set.singleton_nonempty i) hh
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩

theorem Minimal.no_small_dihedral {b : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (h : Minimal H) (hl : 1 ≤ b) (hh : b ≤ 4)
    (e : (Fin b × Fin 4) ⊕ J ≃ I) {p : H →* Perm (Fin b × Fin 4)} {q : H →* Perm J}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (p g) (q g) x))
    (hr : ∀ g : H, ∃ w : PairWords b, mapPairs w = p g) : False := by
  have : NeZero b := ⟨by omega⟩
  apply h.failure
  intro W _ _ _ σ _ A hp
  refine delete_parts h.degree e he σ hp (vector_dihedral_small hl hh (hp.submatrix _) ?_)
  rintro ⟨_,g,rfl⟩
  exact hr g

end Reduction
end Lieb
