module

public import LiebMasterReductionLean.SignedHadamard
public import LiebMasterReductionLean.MinimalOrbit

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem squares_on_image (hs : SignedBlocks) (f : K → Perm I)
    (hf : Function.Injective f) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    ∑ k, ‖term A (f k)‖^2 ≤ A.permanent.re^2 := by
  refine le_trans ?_ (square_bound hs hp)
  rw [← Finset.sum_image (f:=fun g => ‖term A g‖^2) hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [DecidableEq K] in
theorem linked_products (hs : SignedBlocks) {f : K → Perm I} {u : K → Perm J}
    (hf : Function.Injective f) (hu : Function.Injective u) {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hp : A.PosSemidef) (hq : B.PosSemidef) :
    ∑ k, ‖term A (f k) * term B (u k)‖ ≤ (A.permanent * B.permanent).re := by
  have ha := squares_on_image hs f hf hp
  have hb := squares_on_image hs u hu hq
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ‖term A (f k)‖) (fun k => ‖term B (u k)‖)
  simp_rw [norm_mul]
  rw [← real_cast (permanent_nonneg hp),← real_cast (permanent_nonneg hq),
    ← Complex.ofReal_mul,Complex.ofReal_re]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (Complex.nonneg_iff.mp (permanent_nonneg hp)).1
      (Complex.nonneg_iff.mp (permanent_nonneg hq)).1)
  rw [mul_pow]
  exact he.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

variable {H : Subgroup (Perm K)}

theorem linked_absolute (hs : SignedBlocks)
    (e : I ⊕ J ≃ K) {p : H →* Perm I} {q : H →* Perm J}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (p g) (q g) x))
    (hl : Function.Injective p) (hr : Function.Injective q)
    {A : Matrix K K ℂ} (hp : A.PosSemidef) :
    ∑ g : H, ‖term A g.val‖ ≤ A.permanent.re := by
  let B := A.submatrix e e
  have hb := hp.submatrix e
  have ht (g : H) : term A g.val = term B (Equiv.sumCongr (p g) (q g)) := by
    rw [term,term,← Equiv.prod_comp e (fun r => A r (g.val r))]
    simp_rw [he]
    rfl
  simp_rw [ht,term_sum]
  refine (linked_products hs hl hr (hb.submatrix Sum.inl) (hb.submatrix Sum.inr)).trans ?_
  exact Complex.re_le_re ((cut_sum hb).trans_eq (perm_reindex A e))

end Reduction
end Lieb
