module

public import LiebMasterReductionLean.LinkedSquares

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

variable {G : Type} [Group G]

def joint (p : G →* Perm I) (q : G →* Perm J) : G →* Perm (I ⊕ J) where
  toFun g := Equiv.sumCongr (p g) (q g)
  map_one' := by rw [map_one,map_one]; exact Perm.ext fun i => by cases i <;> rfl
  map_mul' := by
    intro g h
    rw [map_mul,map_mul]
    exact Perm.ext fun i => by cases i <;> rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem same_fibres {p : G →* Perm I} {q : G →* Perm J} (hk : p.ker = q.ker)
    (g h : G) : p g = p h ↔ q g = q h := by
  have he : g*h⁻¹ ∈ p.ker ↔ g*h⁻¹ ∈ q.ker := hk ▸ Iff.rfl
  simpa only [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] using he

theorem vector_linked (hs : SignedBlocks) {p : G →* Perm I} {q : G →* Perm J}
    (hk : p.ker = q.ker) {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hp : A.PosSemidef) :
    VectorAt (joint p q).range A := by
  have ht (g : (joint p q).range) : ∃ x, joint p q x = g.val := g.property
  choose s h using ht
  have he (g k : (joint p q).range) (hx : p (s g) = p (s k)) : g = k := by
    apply Subtype.ext
    rw [← h,← h]
    change Equiv.sumCongr _ _ = Equiv.sumCongr _ _
    rw [hx,(same_fibres hk _ _).mp hx]
  have hl : Function.Injective (fun g => p (s g)) := fun _ _ => he _ _
  have hr : Function.Injective (fun g => q (s g)) := fun _ _ hh => he _ _ ((same_fibres hk _ _).mpr hh)
  have hg (g : (joint p q).range) : term A g.val =
      term (A.submatrix Sum.inl Sum.inl) (p (s g)) *
        term (A.submatrix Sum.inr Sum.inr) (q (s g)) := by
    rw [← h]
    exact term_sum _ _ _
  apply vector_of_absolute hp
  simp_rw [hg]
  exact (linked_products hs hl hr (hp.submatrix _) (hp.submatrix _)).trans
    (Complex.re_le_re (cut_sum hp))

theorem Minimal.no_linked {L : Type} [Fintype L] [DecidableEq L] {H : Subgroup (Perm L)}
    [Nonempty (I ⊕ J)] (h : Minimal H) (hs : SignedBlocks)
    (e : (I ⊕ J) ⊕ K ≃ L) {p : H →* Perm I} {q : H →* Perm J} {r : H →* Perm K}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (joint p q g) (r g) x))
    (hk : p.ker = q.ker) : False := by
  apply h.failure
  intro W _ _ _ σ _ A hp
  exact delete_parts h.degree e he σ hp (vector_linked hs hk (hp.submatrix _))

end Reduction
end Lieb
