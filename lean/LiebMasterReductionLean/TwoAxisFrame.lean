module

public import LiebMasterReductionLean.QuarticProduct

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairAxes.Spectrum
open Real Tilt _root_.Lieb.Affine Fock PairCov PairCov.Trial Axis
variable {d : ℕ} (S : Spectrum d) {X : Columns d}

variable {i j : Fin d} {a L : ℝ}

theorem zero_else (hi : S.f i ≠ 0) (hj : S.f j ≠ 0) (hne : i ≠ j)
    {l : Fin d} (hl : l ≠ i) (hl' : l ≠ j) : S.f l = 0 := by
  by_contra hz
  have hm : ({l,i,j} : Finset (Fin d)) ⊆ Finset.univ.filter (fun x => S.f x ≠ 0) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [hi,hj,hz]
  have hc := (Finset.card_le_card hm).trans S.support
  simp [hne,hl,hl'] at hc

theorem sum_two {M : Type} [AddCommMonoid M] (hi : S.f i ≠ 0) (hj : S.f j ≠ 0)
    (hne : i ≠ j) (v : Fin d → M) (h : ∀ k, S.f k = 0 → v k = 0) :
    ∑ k, v k = v i + v j := by
  have he : ∑ k ∈ ({i,j} : Finset (Fin d)), v k = ∑ k, v k := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact h _ (S.zero_else hi hj hne hl.1 hl.2)
  rw [← he,Finset.sum_insert (by simp [hne]),Finset.sum_singleton]

theorem pair_unit (hi : S.f i ≠ 0) (hj : S.f j ≠ 0) (hne : i ≠ j) :
    S.f i ^ 2 + S.f j ^ 2 = 1 :=
  (S.sum_two hi hj hne (fun k => S.f k^2) (by intro k hk; simp [hk])).symm.trans S.unit

theorem regular_large (hs : S.Admissible a L) (ha : 1 ≤ a)
    (hm : ∑ k, S.f k = L) (hl : 1 ≤ L) (hu : L < 1.24) : L ≤ 1.01 := by
  have hf (k) (hk : S.f k ≠ 0) : 0.287 ≤ S.f k := by
    have hv := S.nn k
    have hp : 0 < a := by linarith
    apply le_of_mul_le_mul_left _ hp
    linarith only [hs k hk,ha,mul_le_mul_of_nonneg_left ha hv,
      mul_le_mul_of_nonneg_left hu.le (mul_nonneg hp.le hv),hp]
  obtain ⟨i,hi⟩ := S.large
  have hi' : S.f i ≠ 0 := by linarith
  by_cases h : ∃ j, j ≠ i ∧ S.f j ≠ 0
  · obtain ⟨j,hj,hj'⟩ := h
    rw [S.sum_two hi' hj' hj.symm S.f (fun _ h => h)] at hm
    have he := S.pair_unit hi' hj' hj.symm
    have ht : 1 ≤ L^2-2*0.287*(L-0.287) := by
      rw [← hm]
      linarith only [he,mul_nonneg (sub_nonneg.mpr (hf i hi')) (sub_nonneg.mpr (hf j hj'))]
    nlinarith
  have he : ∑ k, S.f k = S.f i :=
    Finset.sum_eq_single_of_mem _ (Finset.mem_univ i)
      (fun j _ hj => by by_contra hn; exact h ⟨j,hj,hn⟩)
  linarith [S.cap i]

end PairAxes.Spectrum
end Lieb
