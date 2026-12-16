module

public import LiebMasterReductionLean.WeakEstimates
public import LiebMasterReductionLean.DuoRegular

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
open PairAxes

def coeff (s : ℝ) := k s*(1+s)/2
def offset (s c d : ℝ) := (1+2*coeff s*c)/(1-2*d^2)
def adjusted (s c d : ℝ) := d*offset s c d

variable {n : ℕ} {S : Spectrum n} {s L c d : ℝ}

theorem coeff_pos (hs : 0 < s) : 0 < coeff s := by
  have := k_pos hs
  unfold coeff
  positivity

theorem coeff_hi (hs : 0 < s) (ht : s ≤ 0.86) : coeff s ≤ 1.59 := by
  have he := mul_le_mul (k_le s) (add_le_add_right ht 1) (by positivity) (by norm_num)
  unfold coeff
  linarith only [he]

theorem weak_half (hs : 0 < s) (hl : 1 ≤ L)
    (he : (1+2*coeff s*L)*d < coeff s) : d < 0.5 := by
  by_contra! h
  have ha := coeff_pos hs
  nlinarith only [he,mul_le_mul_of_nonneg_left hl ha.le,h,
    mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ 1+2*coeff s*L)]

theorem weak_bounds (hs : 0.1 ≤ s) (ht : s ≤ 0.86) (hl : 1 ≤ L)
    (hd : 0 < d) (hc : 0.5 ≤ c) (hu : c^2+d^2 = 1) (hL : c+d = L)
    (he : (1+2*coeff s*L)*d < coeff s) : Params s d := by
  have hp : 0 < s := by linarith
  have ha := coeff_pos hp
  refine ⟨hs,ht,hd,?_,?_⟩
  · have hr : coeff s ≤ 0.6*s*(1+2*coeff s) := by
      unfold coeff
      linarith only [k_ratio hs ht]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+2*coeff s)
    linarith only [he,hr,mul_le_mul_of_nonneg_left hl (mul_pos ha hd).le]
  by_contra! h
  have hm : 1.285 < L := by
    by_contra! hb
    rw [← hL] at hb hl
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 0.35 ≤ c by linarith)) (sub_nonneg.mpr h.le)]
  have hh := coeff_hi hp ht
  linarith only [he,hh,mul_le_mul_of_nonneg_left hm.le ha.le,
    mul_le_mul_of_nonneg_left h.le (by nlinarith : 0 ≤ 1+2*coeff s*L)]

/-- The two nonzero axes exist intrinsically whenever the product
replacement fails. No spare coordinate or rank hypothesis is required. -/
structure Split (S : Spectrum n) (s L : ℝ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  major : 0.5 ≤ S.f i
  params : Params s (S.f j)
  total : S.f i + S.f j = L
  fails : (1+2*coeff s*L)*S.f j < coeff s

theorem split_exists (hs : 0.1 ≤ s) (ht : s ≤ 0.86) (hl : 1 ≤ L)
    (hL : ∑ l, S.f l = L) (h : ¬ S.Admissible (coeff s) L) :
    Nonempty (Split S s L) := by
  unfold Spectrum.Admissible at h
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  obtain ⟨i,hi⟩ := S.large
  have hn := weak_half (by linarith : 0 < s) hl he
  have hi' : S.f i ≠ 0 := by linarith
  have hne : i ≠ j := by intro h; rw [h] at hi; linarith
  rw [S.sum_two hi' hj hne S.f (fun _ h => h)] at hL
  exact ⟨i,j,hne,hi,weak_bounds hs ht hl (lt_of_le_of_ne (S.nn j) hj.symm) hi
    (S.pair_unit hi' hj hne) hL he,hL,he⟩

end WeakAxis
end Lieb
