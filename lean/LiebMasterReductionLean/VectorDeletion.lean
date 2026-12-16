module

public import LiebMasterReductionLean.FiberKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {G I J : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

theorem vector_joint (ρ : Representation ℂ G V) {p : G →* Perm I} {q : G →* Perm J}
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hh : Upper (residual p q).range) {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hv : VectorAt p.range A) :
    (ρ.character 1)⁻¹ * (∑ g, ρ.character g * (term A (p g) * term B (q g))) ≤
      A.permanent * B.permanent := by
  have hc : Positive ρ.character := (character_facts ρ).1
  have ht := vector_transfer p hv (hc.product (positive_term hb q))
  have hn : 0 ≤ (ρ.character 1)⁻¹ := by
    rw [Representation.char_one]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  simp_rw [mul_right_comm (ρ.character _) (term B _),mul_assoc (ρ.character _)] at ht
  refine (mul_le_mul_of_nonneg_left ht hn).trans ?_
  rw [← mul_assoc,mul_comm A.permanent]
  exact mul_le_mul_of_nonneg_right (kernel_upper ρ hf hh hb) (permanent_nonneg ha)

omit [DecidableEq I] in
theorem lower_degree [Nonempty I] (ih : UpperBelow (Fintype.card (I ⊕ J)))
    (N : Subgroup (Perm J)) : Upper N := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    intro W _ _ _ σ _ A ha
    exact (dominance_of_terms σ ha (fun g => by simp [term])).2
  | inr h =>
    apply ih J
    rw [Fintype.card_sum]
    exact Nat.lt_add_of_pos_left Fintype.card_pos

variable {H : Subgroup (Perm (I ⊕ J))} {p : H →* Perm I} {q : H →* Perm J}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem faithful_split (he : ∀ g : H, g.val = Equiv.sumCongr (p g) (q g))
    (g h : H) (hp : p g = p h) (hq : q g = q h) : g = h := by
  apply Subtype.ext
  rw [he,he,hp,hq]

/-- Delete an invariant set with a regular convolution bound. Both action
maps may have kernels and the subgroup need not split as a direct product. -/
theorem vector_deletion [Nonempty I] (ih : UpperBelow (Fintype.card (I ⊕ J)))
    (he : ∀ g : H, g.val = Equiv.sumCongr (p g) (q g))
    (ρ : Representation ℂ H V) {C : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hp : C.PosSemidef)
    (hv : VectorAt p.range (C.submatrix Sum.inl Sum.inl)) :
    immanant ρ.character C ≤ C.permanent := by
  rw [immanant]
  simp_rw [he,term_sum]
  exact (vector_joint ρ (faithful_split he) (lower_degree ih _)
    (hp.submatrix _) (hp.submatrix _) hv).trans (cut_sum hp)

end Reduction
end Lieb
