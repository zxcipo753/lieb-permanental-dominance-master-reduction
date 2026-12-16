module

public import LiebMasterReductionLean.QuartetLoad

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

open Panels Real

theorem cubic_tangent {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    5/3*u^3 + 5/2*u*(y^2-u^2) ≤ 5/3*y^3 := by
  linarith only [mul_nonneg (sq_nonneg (y-u)) (show 0 ≤ 2*y+u by positivity)]

theorem sharp_small {e : Edges} (hs : S e ≤ 2) {y : ℝ} (hy : 0 ≤ y)
    (he : y^2 = load (corr e)-1) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re ≤ 8/3 ∧
    (lineSum χ (corr e)).re ≤ 1+5/3*y^3 := by
  let u := √(S e/2)
  have hu : 0 ≤ u := sqrt_nonneg _
  have ht : S e = 2*u^2 := by
    unfold u
    rw [Real.sq_sqrt (div_nonneg (S_nonneg _) (by norm_num))]
    ring
  have hv : u ≤ 1 := by nlinarith only [ht,hs,hu]
  have hp := price_small hu hv ht hn
  constructor
  · linarith only [hp,pow_le_one₀ hu hv (n := 3),Q_nonneg e]
  rcases hu.eq_or_lt with hz|hz
  · rw [← hz] at hp
    linarith only [hp,pow_nonneg hy 3,Q_nonneg e]
  have hl := load_lower (t := u^2) (by positivity) ht
  have hh : -(Q e)/4 ≤ 5/2*u*(y^2-u^2) := by
    linarith only [mul_le_mul_of_nonneg_left (show u^2-jSlope (u^2)*Q e/4 ≤ y^2 by
      linarith only [hl,he]) hu, mul_le_mul_of_nonneg_right (small_slope hz hv) (Q_nonneg e)]
  linarith only [hp,hh,cubic_tangent hu hy]

theorem sharp_large {e : Edges} (hp : (corr e).PosSemidef)
    (hs : 2 ≤ S e) {y : ℝ} (hy : 0 ≤ y) (he : y^2 = load (corr e)-1)
    {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re ≤ 8/3 ∧
    (lineSum χ (corr e)).re ≤ 1+5/3*y^3 := by
  have hm := price_large hp hs hn
  refine ⟨hm,?_⟩
  rcases le_total 1 y with h|h
  · linarith only [hm,one_le_pow₀ h (n := 3)]
  have hl := load_lower (show 0 < S e/2 by linarith) (by ring : S e = 2*(S e/2))
  have hq := mul_le_mul_of_nonneg_right (large_slope (show 1 ≤ S e/2 by linarith)) (Q_nonneg e)
  have hu : S e ≤ 3 := by
    linarith only [hl,hq,he,Q_upper hp,pow_le_one₀ hy h (n := 2)]
  linarith only [large_variance hp hs hu hn,hl,hq,he,cubic_tangent zero_le_one hy]

/-- Section 4 sharp price bounds. The three-halves power is written
as the cube of the nonnegative square root. -/
theorem sharp {G : Square 4} (hp : G.PosSemidef) (hu : ∀ i, G i i = 1)
    {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    1 ≤ load G ∧ (lineSum χ G).re ≤ 8/3 ∧
      (lineSum χ G).re ≤ 1+5/3*(√(load G-1))^3 := by
  have hg := corr_read hp.isHermitian hu
  rw [← hg]
  have hl := load_ge (readEdges G)
  refine ⟨hl,?_⟩
  rcases le_total (S (readEdges G)) 2 with h|h
  · exact sharp_small h (sqrt_nonneg _) (sq_sqrt (sub_nonneg.mpr hl)) hn
  exact sharp_large (hg ▸ hp) h (sqrt_nonneg _) (sq_sqrt (sub_nonneg.mpr hl)) hn

end Quartet
end Lieb
