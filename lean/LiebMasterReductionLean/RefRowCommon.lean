module

public import LiebMasterReductionLean.CosetRowBase

/-!
# Norm bounds and segment checks for the reflection comparison

Provides:
1. Weighted `ℓ^2` (`refNorm4`) and `ℓ^(5/2)` (`refNorm5`) norms, their monotonicity,
   homogeneity, subadditivity (Minkowski via `convexOn_rpow`), and convex-hull extension from
   the two endpoints `(e^2, e^2/2)` and `(e^2/2, e^2)` to all `0 ≤ h, k' ≤ e^2, h + k' ≤ 3/2 * e^2`.
2. The tree and segment verifiers, including the proof of the common leaf bound.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace CosetCert

open Fixed EdgeCert

private lemma u_pos_z : (0 : ℤ) < U := Fixed.unit_z
private lemma u_pos_r : (0 : ℝ) < U := Fixed.unit_pos

section RefNorms

/-- Weighted `q = 4` norm `N_4(x, y, z) = (x^2 + y^2 + (6/5) z^2)^(1/2)`. -/
def refNorm4 (x y z : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2 + 6 / 5 * z ^ 2) ^ (1 / 2 : ℝ)

/-- Weighted `q = 5` norm `N_5(x, y, z) = (x^(5/2) + y^(5/2) + 2 z^(5/2))^(2/5)`. -/
def refNorm5 (x y z : ℝ) : ℝ :=
  (x ^ (5 / 2 : ℝ) + y ^ (5 / 2 : ℝ) + 2 * z ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ)

lemma weighted_minkowski {r w : ℝ} (hr : 1 ≤ r) (hw : 0 < w)
    {x1 y1 z1 x2 y2 z2 : ℝ}
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1)
    (hx2 : 0 ≤ x2) (hy2 : 0 ≤ y2) (hz2 : 0 ≤ z2) :
    ((x1 + x2) ^ r + (y1 + y2) ^ r + w * (z1 + z2) ^ r) ^ (1 / r) ≤
    (x1 ^ r + y1 ^ r + w * z1 ^ r) ^ (1 / r) + (x2 ^ r + y2 ^ r + w * z2 ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  set A := (x1 ^ r + y1 ^ r + w * z1 ^ r) ^ (1 / r)
  set B := (x2 ^ r + y2 ^ r + w * z2 ^ r) ^ (1 / r)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hAr : A ^ r = x1 ^ r + y1 ^ r + w * z1 ^ r := by
    dsimp only [A]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hBr : B ^ r = x2 ^ r + y2 ^ r + w * z2 ^ r := by
    dsimp only [B]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have hsum0 : x1 ^ r + y1 ^ r + w * z1 ^ r = 0 := by
      rw [← hAr, ← hA0, Real.zero_rpow hr0.ne']
    have hx10 : x1 = 0 := by
      have : x1 ^ r = 0 := by linarith [Real.rpow_nonneg hx1 r, Real.rpow_nonneg hy1 r, mul_nonneg hw.le (Real.rpow_nonneg hz1 r)]
      exact (Real.rpow_eq_zero hx1 hr0.ne').mp this
    have hy10 : y1 = 0 := by
      have : y1 ^ r = 0 := by linarith [Real.rpow_nonneg hx1 r, Real.rpow_nonneg hy1 r, mul_nonneg hw.le (Real.rpow_nonneg hz1 r)]
      exact (Real.rpow_eq_zero hy1 hr0.ne').mp this
    have hz10 : z1 = 0 := by
      have : w * z1 ^ r = 0 := by linarith [Real.rpow_nonneg hx1 r, Real.rpow_nonneg hy1 r, mul_nonneg hw.le (Real.rpow_nonneg hz1 r)]
      exact (Real.rpow_eq_zero hz1 hr0.ne').mp ((mul_eq_zero.mp this).resolve_left hw.ne')
    rw [hx10, hy10, hz10, ← hA0]; simp [B]
  rcases hB_nn.eq_or_lt with hB0 | hBpos
  · have hsum0 : x2 ^ r + y2 ^ r + w * z2 ^ r = 0 := by
      rw [← hBr, ← hB0, Real.zero_rpow hr0.ne']
    have hx20 : x2 = 0 := by
      have : x2 ^ r = 0 := by linarith [Real.rpow_nonneg hx2 r, Real.rpow_nonneg hy2 r, mul_nonneg hw.le (Real.rpow_nonneg hz2 r)]
      exact (Real.rpow_eq_zero hx2 hr0.ne').mp this
    have hy20 : y2 = 0 := by
      have : y2 ^ r = 0 := by linarith [Real.rpow_nonneg hx2 r, Real.rpow_nonneg hy2 r, mul_nonneg hw.le (Real.rpow_nonneg hz2 r)]
      exact (Real.rpow_eq_zero hy2 hr0.ne').mp this
    have hz20 : z2 = 0 := by
      have : w * z2 ^ r = 0 := by linarith [Real.rpow_nonneg hx2 r, Real.rpow_nonneg hy2 r, mul_nonneg hw.le (Real.rpow_nonneg hz2 r)]
      exact (Real.rpow_eq_zero hz2 hr0.ne').mp ((mul_eq_zero.mp this).resolve_left hw.ne')
    rw [hx20, hy20, hz20, ← hB0]; simp [A]
  have hAB : 0 < A + B := add_pos hApos hBpos
  set θ := A / (A + B)
  have hθ0 : 0 ≤ θ := div_nonneg hApos.le hAB.le
  have h1θ0 : 0 ≤ 1 - θ := by
    have : 1 - θ = B / (A + B) := by dsimp only [θ]; field_simp [hAB.ne']; ring
    rw [this]; exact div_nonneg hBpos.le hAB.le
  have hconv := convexOn_rpow hr
  have hstep : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ((u + v) / (A + B)) ^ r ≤ θ * (u / A) ^ r + (1 - θ) * (v / B) ^ r := by
    intro u v hu hv
    have heq : (u + v) / (A + B) = θ * (u / A) + (1 - θ) * (v / B) := by
      dsimp only [θ]; field_simp [hApos.ne', hBpos.ne', hAB.ne']; ring
    rw [heq]
    exact hconv.2 (div_nonneg hu hApos.le) (div_nonneg hv hBpos.le) hθ0 h1θ0 (add_sub_cancel θ 1)
  have hsum : ((x1 + x2) / (A + B)) ^ r + ((y1 + y2) / (A + B)) ^ r + w * ((z1 + z2) / (A + B)) ^ r ≤ 1 := by
    have h1 := hstep x1 x2 hx1 hx2
    have h2 := hstep y1 y2 hy1 hy2
    have h3 := mul_le_mul_of_nonneg_left (hstep z1 z2 hz1 hz2) hw.le
    have hdivA : (x1 / A) ^ r + (y1 / A) ^ r + w * (z1 / A) ^ r = 1 := by
      rw [Real.div_rpow hx1 hApos.le, Real.div_rpow hy1 hApos.le, Real.div_rpow hz1 hApos.le]
      have hAr_pos : 0 < A ^ r := Real.rpow_pos_of_pos hApos r
      field_simp [hAr_pos.ne']; linarith
    have hdivB : (x2 / B) ^ r + (y2 / B) ^ r + w * (z2 / B) ^ r = 1 := by
      rw [Real.div_rpow hx2 hBpos.le, Real.div_rpow hy2 hBpos.le, Real.div_rpow hz2 hBpos.le]
      have hBr_pos : 0 < B ^ r := Real.rpow_pos_of_pos hBpos r
      field_simp [hBr_pos.ne']; linarith
    nlinarith
  have hmul : (x1 + x2) ^ r + (y1 + y2) ^ r + w * (z1 + z2) ^ r ≤ (A + B) ^ r := by
    rw [Real.div_rpow (add_nonneg hx1 hx2) hAB.le, Real.div_rpow (add_nonneg hy1 hy2) hAB.le,
      Real.div_rpow (add_nonneg hz1 hz2) hAB.le] at hsum
    have hABr : 0 < (A + B) ^ r := Real.rpow_pos_of_pos hAB r
    have := mul_le_mul_of_nonneg_right hsum hABr.le
    field_simp [hABr.ne'] at this
    linarith
  calc ((x1 + x2) ^ r + (y1 + y2) ^ r + w * (z1 + z2) ^ r) ^ (1 / r)
      ≤ ((A + B) ^ r) ^ (1 / r) := Real.rpow_le_rpow (by positivity) hmul (by positivity)
    _ = A + B := by rw [← Real.rpow_mul hAB.le, mul_one_div_cancel hr0.ne', Real.rpow_one]

lemma refNorm4_add_le {x1 y1 z1 x2 y2 z2 : ℝ}
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1)
    (hx2 : 0 ≤ x2) (hy2 : 0 ≤ y2) (hz2 : 0 ≤ z2) :
    refNorm4 (x1 + x2) (y1 + y2) (z1 + z2) ≤ refNorm4 x1 y1 z1 + refNorm4 x2 y2 z2 := by
  unfold refNorm4
  have h := weighted_minkowski (r := 2) (w := 6 / 5) (by norm_num) (by norm_num) hx1 hy1 hz1 hx2 hy2 hz2
  simpa only [Real.rpow_two] using h

lemma refNorm5_add_le {x1 y1 z1 x2 y2 z2 : ℝ}
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1)
    (hx2 : 0 ≤ x2) (hy2 : 0 ≤ y2) (hz2 : 0 ≤ z2) :
    refNorm5 (x1 + x2) (y1 + y2) (z1 + z2) ≤ refNorm5 x1 y1 z1 + refNorm5 x2 y2 z2 := by
  unfold refNorm5
  have h := weighted_minkowski (r := 5 / 2) (w := 2) (by norm_num) (by norm_num) hx1 hy1 hz1 hx2 hy2 hz2
  have hinv : (1 : ℝ) / (5 / 2 : ℝ) = 2 / 5 := by norm_num
  rwa [hinv] at h

lemma refNorm4_smul {c x y z : ℝ} (hc : 0 ≤ c) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hz : 0 ≤ z) :
    refNorm4 (c * x) (c * y) (c * z) = c * refNorm4 x y z := by
  unfold refNorm4
  have heq : (c * x) ^ 2 + (c * y) ^ 2 + 6 / 5 * (c * z) ^ 2 = c ^ 2 * (x ^ 2 + y ^ 2 + 6 / 5 * z ^ 2) := by ring
  rw [heq, Real.mul_rpow (sq_nonneg c) (by positivity), ← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
  norm_num

lemma refNorm5_smul {c x y z : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    refNorm5 (c * x) (c * y) (c * z) = c * refNorm5 x y z := by
  unfold refNorm5
  rw [Real.mul_rpow hc hx, Real.mul_rpow hc hy, Real.mul_rpow hc hz]
  have heq : c ^ (5 / 2 : ℝ) * x ^ (5 / 2 : ℝ) + c ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ) +
      2 * (c ^ (5 / 2 : ℝ) * z ^ (5 / 2 : ℝ)) =
      c ^ (5 / 2 : ℝ) * (x ^ (5 / 2 : ℝ) + y ^ (5 / 2 : ℝ) + 2 * z ^ (5 / 2 : ℝ)) := by ring
  rw [heq, Real.mul_rpow (Real.rpow_nonneg hc _) (by positivity), ← Real.rpow_mul hc]
  norm_num

lemma refNorm4_mono {x1 y1 z1 x2 y2 z2 : ℝ}
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1)
    (hx : x1 ≤ x2) (hy : y1 ≤ y2) (hz : z1 ≤ z2) :
    refNorm4 x1 y1 z1 ≤ refNorm4 x2 y2 z2 := by
  unfold refNorm4
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [pow_le_pow_left₀ hx1 hx 2, pow_le_pow_left₀ hy1 hy 2, pow_le_pow_left₀ hz1 hz 2]) (by norm_num)

lemma refNorm5_mono {x1 y1 z1 x2 y2 z2 : ℝ}
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1)
    (hx : x1 ≤ x2) (hy : y1 ≤ y2) (hz : z1 ≤ z2) :
    refNorm5 x1 y1 z1 ≤ refNorm5 x2 y2 z2 := by
  unfold refNorm5
  exact Real.rpow_le_rpow (by positivity)
    (by
      have h1 := Real.rpow_le_rpow hx1 hx (by norm_num : (0 : ℝ) ≤ 5 / 2)
      have h2 := Real.rpow_le_rpow hy1 hy (by norm_num : (0 : ℝ) ≤ 5 / 2)
      have h3 := Real.rpow_le_rpow hz1 hz (by norm_num : (0 : ℝ) ≤ 5 / 2)
      linarith) (by norm_num)

lemma refNorm4_endpoints {A C D B J e h k' R : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (_he : 0 ≤ e) (hh0 : 0 ≤ h) (hh1 : h ≤ e ^ 2) (hk0 : 0 ≤ k') (hk1 : k' ≤ e ^ 2)
    (hsum : h + k' ≤ 3 / 2 * e ^ 2)
    (he1 : refNorm4 (A + B * e ^ 2) (C + B * (e ^ 2 / 2)) (D + J * (e ^ 2 / 2)) ≤ R)
    (he2 : refNorm4 (A + B * (e ^ 2 / 2)) (C + B * e ^ 2) (D + J * e ^ 2) ≤ R) :
    refNorm4 (A + B * h) (C + B * k') (D + J * k') ≤ R := by
  rcases eq_or_lt_of_le (sq_nonneg e) with he0 | hepos
  · have hh_eq : h = 0 := le_antisymm (he0 ▸ hh1) hh0
    have hk_eq : k' = 0 := le_antisymm (he0 ▸ hk1) hk0
    rw [hh_eq, hk_eq]; rw [← he0] at he1; simpa using he1
  · set θ := max 0 (2 * h / e ^ 2 - 1)
    have hθ0 : 0 ≤ θ := le_max_left _ _
    have hθ1 : θ ≤ 1 := max_le (by norm_num) (by rw [sub_le_iff_le_add, div_le_iff₀ hepos]; linarith)
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    have hh_le : h ≤ θ * e ^ 2 + (1 - θ) * (e ^ 2 / 2) := by
      have h1 : 2 * h / e ^ 2 - 1 ≤ θ := le_max_right _ _
      have h2 : 2 * h - e ^ 2 ≤ θ * e ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 hepos.le
        rw [sub_mul, div_mul_cancel₀ _ hepos.ne'] at this; linarith
      linarith
    have hk_le : k' ≤ θ * (e ^ 2 / 2) + (1 - θ) * e ^ 2 := by
      have h1 : θ ≤ 2 - 2 * k' / e ^ 2 := by
        refine max_le ?_ ?_
        · rw [le_sub_iff_add_le, zero_add, div_le_iff₀ hepos]; linarith
        · have : 2 * h / e ^ 2 + 2 * k' / e ^ 2 ≤ 3 := by
            rw [← add_div, div_le_iff₀ hepos]; linarith
          linarith
      have h2 : θ * e ^ 2 ≤ 2 * e ^ 2 - 2 * k' := by
        have := mul_le_mul_of_nonneg_right h1 hepos.le
        rw [sub_mul, div_mul_cancel₀ _ hepos.ne'] at this; linarith
      linarith
    have hm := refNorm4_mono (by positivity) (by positivity) (by positivity)
      (show A + B * h ≤ θ * (A + B * e ^ 2) + (1 - θ) * (A + B * (e ^ 2 / 2)) by nlinarith)
      (show C + B * k' ≤ θ * (C + B * (e ^ 2 / 2)) + (1 - θ) * (C + B * e ^ 2) by nlinarith)
      (show D + J * k' ≤ θ * (D + J * (e ^ 2 / 2)) + (1 - θ) * (D + J * e ^ 2) by nlinarith)
    have htr := refNorm4_add_le (x1 := θ * (A + B * e ^ 2)) (y1 := θ * (C + B * (e ^ 2 / 2)))
      (z1 := θ * (D + J * (e ^ 2 / 2))) (x2 := (1 - θ) * (A + B * (e ^ 2 / 2)))
      (y2 := (1 - θ) * (C + B * e ^ 2)) (z2 := (1 - θ) * (D + J * e ^ 2))
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    rw [refNorm4_smul hθ0 (x := A + B * e ^ 2) (y := C + B * (e ^ 2 / 2)) (z := D + J * (e ^ 2 / 2)) (by positivity) (by positivity) (by positivity),
      refNorm4_smul h1θ0 (x := A + B * (e ^ 2 / 2)) (y := C + B * e ^ 2) (z := D + J * e ^ 2) (by positivity) (by positivity) (by positivity)] at htr
    nlinarith

lemma refNorm5_endpoints {A C D B J e h k' R : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (_he : 0 ≤ e) (hh0 : 0 ≤ h) (hh1 : h ≤ e ^ 2) (hk0 : 0 ≤ k') (hk1 : k' ≤ e ^ 2)
    (hsum : h + k' ≤ 3 / 2 * e ^ 2)
    (he1 : refNorm5 (A + B * e ^ 2) (C + B * (e ^ 2 / 2)) (D + J * (e ^ 2 / 2)) ≤ R)
    (he2 : refNorm5 (A + B * (e ^ 2 / 2)) (C + B * e ^ 2) (D + J * e ^ 2) ≤ R) :
    refNorm5 (A + B * h) (C + B * k') (D + J * k') ≤ R := by
  rcases eq_or_lt_of_le (sq_nonneg e) with he0 | hepos
  · have hh_eq : h = 0 := le_antisymm (he0 ▸ hh1) hh0
    have hk_eq : k' = 0 := le_antisymm (he0 ▸ hk1) hk0
    rw [hh_eq, hk_eq]; rw [← he0] at he1; simpa using he1
  · set θ := max 0 (2 * h / e ^ 2 - 1)
    have hθ0 : 0 ≤ θ := le_max_left _ _
    have hθ1 : θ ≤ 1 := max_le (by norm_num) (by rw [sub_le_iff_le_add, div_le_iff₀ hepos]; linarith)
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    have hh_le : h ≤ θ * e ^ 2 + (1 - θ) * (e ^ 2 / 2) := by
      have h1 : 2 * h / e ^ 2 - 1 ≤ θ := le_max_right _ _
      have h2 : 2 * h - e ^ 2 ≤ θ * e ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 hepos.le
        rw [sub_mul, div_mul_cancel₀ _ hepos.ne'] at this; linarith
      linarith
    have hk_le : k' ≤ θ * (e ^ 2 / 2) + (1 - θ) * e ^ 2 := by
      have h1 : θ ≤ 2 - 2 * k' / e ^ 2 := by
        refine max_le ?_ ?_
        · rw [le_sub_iff_add_le, zero_add, div_le_iff₀ hepos]; linarith
        · have : 2 * h / e ^ 2 + 2 * k' / e ^ 2 ≤ 3 := by
            rw [← add_div, div_le_iff₀ hepos]; linarith
          linarith
      have h2 : θ * e ^ 2 ≤ 2 * e ^ 2 - 2 * k' := by
        have := mul_le_mul_of_nonneg_right h1 hepos.le
        rw [sub_mul, div_mul_cancel₀ _ hepos.ne'] at this; linarith
      linarith
    have hm := refNorm5_mono (by positivity) (by positivity) (by positivity)
      (show A + B * h ≤ θ * (A + B * e ^ 2) + (1 - θ) * (A + B * (e ^ 2 / 2)) by nlinarith)
      (show C + B * k' ≤ θ * (C + B * (e ^ 2 / 2)) + (1 - θ) * (C + B * e ^ 2) by nlinarith)
      (show D + J * k' ≤ θ * (D + J * (e ^ 2 / 2)) + (1 - θ) * (D + J * e ^ 2) by nlinarith)
    have htr := refNorm5_add_le (x1 := θ * (A + B * e ^ 2)) (y1 := θ * (C + B * (e ^ 2 / 2)))
      (z1 := θ * (D + J * (e ^ 2 / 2))) (x2 := (1 - θ) * (A + B * (e ^ 2 / 2)))
      (y2 := (1 - θ) * (C + B * e ^ 2)) (z2 := (1 - θ) * (D + J * e ^ 2))
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    rw [refNorm5_smul hθ0 (x := A + B * e ^ 2) (y := C + B * (e ^ 2 / 2)) (z := D + J * (e ^ 2 / 2)) (by positivity) (by positivity) (by positivity),
      refNorm5_smul h1θ0 (x := A + B * (e ^ 2 / 2)) (y := C + B * e ^ 2) (z := D + J * e ^ 2) (by positivity) (by positivity) (by positivity)] at htr
    nlinarith

end RefNorms

/-- Exact diagonal constraints `(r10)` + `(detshape)` for Proposition 6.4 (`refprop`). -/
structure RefDiagCond (s p d V b : ℝ) : Prop where
  hs0 : 0 ≤ s
  hs1 : s ≤ 6
  hp1 : 1 ≤ p
  hp24 : p ≤ 24
  hd0 : 0 ≤ d
  hV0 : 0 ≤ V
  hb0 : 0 ≤ b
  hp_lo1 : 1 + s / 3 ≤ p
  hp_lo2 : s ≤ p
  hp_lo3 : 1 + s - (2 * s / 3) ^ (3 / 2 : ℝ) - s ^ 2 / 4 ≤ p
  hp_hi : p ≤ (1 + s / 2) ^ 2 + (2 * s / 3) ^ (3 / 2 : ℝ) - V / 4 -
    (2 * s / 3) ^ (3 / 2 : ℝ) * max 0 (3 * (if s = 0 then 0 else V / s ^ 2) - 1) / 4
  hd_shape : d ≤ (1 + 3 * Real.sqrt (s / 6)) * (1 - Real.sqrt (s / 6)) ^ 3
  hd_hi1 : d ≤ 1 - s / 6
  hd_hi2 : d ≤ 1 - s + (2 * s / 3) ^ (3 / 2 : ℝ) + s ^ 2 / 4
  hV_hi1 : V ≤ s ^ 2
  hV_hi2 : V ≤ s
  hV_hi3 : V ≤ 6 - s
  hb_ge1 : Real.sqrt (1 + s) ≤ 1 + b
  hb_ge2 : 0 < s →
    let μ := 1 + s / 2
    μ * exp (-(V / s ^ 2) * (log μ - (μ - 1) / μ)) ≤ 1 + b

/-- Target scalar reflection inequality `(r13)` for both `q = 4` (`η = 4/5`) and `q = 5` (`η = 3/5`). -/
def R13Goal (s p d b x : ℝ) : Prop :=
  let e := Balance.radius x - b
  let f := (p + d) / (2 * p)
  let X := f ^ 2 * p ^ (6 / 5 : ℝ)
  let o := min (1 / 2) ((s + s ^ 2 / 6) / p)
  let Y := o ^ 2 * p ^ (6 / 5 : ℝ)
  let Z := min Y (p ^ (1 / 5 : ℝ))
  let B := (5 : ℝ) ^ (-8 / 25 : ℝ) * p ^ (1 / 5 : ℝ) * f ^ (61 / 125 : ℝ)
  let J := (5 : ℝ) ^ (-8 / 25 : ℝ) * p ^ (-11 / 250 : ℝ)
  (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ e ^ 2 → 0 ≤ k' → k' ≤ e ^ 2 → h + k' ≤ 3 / 2 * e ^ 2 →
    exp (l * f) * refNorm4 (X * exp (-l) + B * h) (Y * exp (-l) + B * k') (Z * exp (-(4 / 5 * l)) + J * k') ≤
    exp (12 * TwoEnds.gain x / 5)) ∧
  (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ e ^ 2 → 0 ≤ k' → k' ≤ e ^ 2 → h + k' ≤ 3 / 2 * e ^ 2 →
    exp (l * f) * refNorm5 (X * exp (-l) + B * h) (Y * exp (-l) + B * k') (Z * exp (-(3 / 5 * l)) + J * k') ≤
    exp (12 * TwoEnds.gain x / 5))

inductive RefTree where
  | empty
  | easy
  | segs (skip : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ))
  | splitS (mid : ℤ) (l r : RefTree)
  | splitP (mid : ℤ) (l r : RefTree)
  deriving Repr

/-- Exact integer norm checks matching `verify_all.py`'s `cost`/`fits`/`both`. -/
def refFits4 (x y z F : ℤ) : Bool :=
  decide (0 ≤ F ∧ 5 * x * x + 5 * y * y + 6 * z * z ≤ 5 * F * F)

def refFits5 (x y z F : ℤ) : Bool :=
  decide (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ F ∧
    x * x * (1 + isqrtZ x) + y * y * (1 + isqrtZ y) + 2 * z * z * (1 + isqrtZ z) ≤ F * F * isqrtZ F)

def refBoth4 (A C D H K F : ℤ) : Bool :=
  refFits4 (A + H) (C + ceilDiv H 2) (D + ceilDiv K 2) F &&
  refFits4 (A + ceilDiv H 2) (C + H) (D + K) F

def refBoth5 (A C D H K F : ℤ) : Bool :=
  refFits5 (A + H) (C + ceilDiv H 2) (D + ceilDiv K 2) F &&
  refFits5 (A + ceilDiv H 2) (C + H) (D + K) F

/-- Check a single radius segment `(j0, j1, k4, k5)` for `(r13)`. -/
def checkRefSeg (X Y Z B J f b : ℤ) (j0 j1 k4 k5 : ℕ) : Bool :=
  let F := (rTableTree.get j0).2
  let r := (rTableTree.get j1).1
  let dr := r - b
  let H := ceilDiv (B * dr * dr) (U * U)
  let K := ceilDiv (J * dr * dr) (U * U)
  let ok4 :=
    if k4 == 0 then refBoth4 X Y Z H K F
    else
      let t := tiltRefTree.get k4
      let x := up X t.1
      let y := up Y t.1
      let w := up Z t.2.2
      let mul := expNegLo (ceilDiv ((k4 : ℤ) * f) 10)
      refBoth4 x y w H K (dn F mul)
  let ok5 :=
    if k5 == 0 then refBoth5 X Y Z H K F
    else
      let t := tiltRefTree.get k5
      let x := up X t.1
      let y := up Y t.1
      let z := up Z t.2.1
      let mul := expNegLo (ceilDiv ((k5 : ℤ) * f) 10)
      refBoth5 x y z H K (dn F mul)
  decide (j0 ≤ j1 ∧ j1 ≤ 1350 ∧ k4 ≤ 80 ∧ k5 ≤ 80 ∧ 0 ≤ dr) && ok4 && ok5

def checkRefSegList (X Y Z B J f b : ℤ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | cur, [] => decide (cur = 1351)
  | cur, (j0, j1, k4, k5) :: rest =>
      decide (j0 = cur) && checkRefSeg X Y Z B J f b j0 j1 k4 k5 &&
      checkRefSegList X Y Z B J f b (j1 + 1) rest

/-- Shared leaf checker for `(r13)`. -/
def checkRefLeafCommon (X Y Z B J f b : ℤ) : RefTree → Bool
  | .easy =>
      decide (B < 12 * U / 10 ∧ J < 12 * U / 10 ∧ X < 50 * U ∧ Y < 50 * U ∧ Z < 50 * U) &&
      refBoth4 X Y Z 0 0 U && refBoth4 0 0 0 B J (82 * U / 100) &&
      refBoth5 X Y Z 0 0 U && refBoth5 0 0 0 B J (82 * U / 100)
  | .segs skip ws =>
      decide (B < 12 * U / 10 ∧ J < 12 * U / 10 ∧ X < 50 * U ∧ Y < 50 * U ∧ Z < 50 * U ∧
        skip ≤ 1351 ∧ (skip = 0 ∨ (rTableTree.get (skip - 1)).1 < b)) &&
      checkRefSegList X Y Z B J f b skip ws
  | _ => false

/-- Check the tiny origin box `[0, 1/256] × [1, 1.01]` on radius indices `1..1350`. -/
def checkRefTiny (ws : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let t := U / 256
  let p := U
  let h := 101 * U / 100
  let B0 := rpowHi (5 * U) (-8) 25
  let a := rpowHi h 6 5
  let l := rpowHi h 1 5
  let o := min (U / 2) (ceilDiv ((6 * U + t) * t) (6 * p))
  let Y := ceilDiv (a * o * o) (U * U)
  let Z := min Y l
  let B := up (up B0 l) (rpowHi U 61 125)
  let J := up B0 (rpowHi p (-11) 250)
  decide (0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ B ∧ 0 ≤ J ∧ B < 12 * U / 10 ∧ J < 12 * U / 10 ∧ Y < 50 * U ∧ Z < 50 * U ∧
    rpowHiArg (5 * U) (-8) 25 ≤ 12 * U ∧ rpowHiArg h 6 5 ≤ 12 * U ∧ rpowHiArg h 1 5 ≤ 12 * U ∧
    rpowHiArg U 61 125 ≤ 12 * U ∧ rpowHiArg p (-11) 250 ≤ 12 * U) &&
  checkRefSegList U Y Z B J U 0 1 ws

def checkRefLeaf (s0 s1 p0 p1 : ℤ) (leaf : RefTree) : Bool :=
  let top := ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U) + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1
  let p := max p0 (max (U + s0 / 3) (max s0 (U + s0 - isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) - 1 - ceilDiv (s1 * s1) (4 * U))))
  let h := min p1 top
  if h < p then
    match leaf with | .empty => decide (0 ≤ s1) | _ => false
  else
    let mu := U + s0 / 2
    let V1 := min U (min (ceilDiv (U * U) s0) (ceilDiv (min (6 * U - s0) (4 * (top - p)) * U * U) (s0 * s0)))
    let tri := isqrtZ ((8 * s0 ^ 3) / (27 * U))
    -- Two factors of U account for the scaled ratio and its fixed-point output.
    let V2 := ceilDiv ((4 * (top - p) + tri) * s1 * s1 * U * U) ((s1 * s1 + 3 * tri * U) * s0 * s0)
    let V := min V1 V2
    let arg := ceilDiv (V * (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu)) U
    let b := max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg)) - U
    let y := isqrtZ ((s0 * U) / 6)
    let d := ceilDiv ((U + 3 * y) * (U - y) ^ 3) (U ^ 3)
    let f := min U (ceilDiv ((p + d) * U) (2 * p))
    let B0 := rpowHi (5 * U) (-8) 25
    let a := rpowHi h 6 5
    let l := rpowHi h 1 5
    let X := ceilDiv (a * f * f) (U * U)
    let o := min (U / 2) (ceilDiv ((6 * U + s1) * s1) (6 * p))
    let Y := ceilDiv (a * o * o) (U * U)
    let Z := min Y l
    let B := up (up B0 l) (rpowHi f 61 125)
    let J := up B0 (rpowHi p (-11) 250)
    decide (0 < s0 ∧ s1 ≤ 6 * U ∧ U ≤ p ∧ h ≤ 24 * U ∧ 0 ≤ arg ∧ 0 ≤ y ∧ y ≤ U ∧
      0 ≤ d ∧ 0 < f ∧ 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ b ∧ 0 ≤ top - p ∧
      rpowHiArg (5 * U) (-8) 25 ≤ 12 * U ∧ rpowHiArg h 6 5 ≤ 12 * U ∧ rpowHiArg h 1 5 ≤ 12 * U ∧
      rpowHiArg f 61 125 ≤ 12 * U ∧ rpowHiArg p (-11) 250 ≤ 12 * U) &&
    checkRefLeafCommon X Y Z B J f b leaf

/-- Check reflection tree on `[s0, s1] × [p0, p1]`. -/
def checkRefTree (s0 s1 p0 p1 : ℤ) : RefTree → Bool
  | .splitS mid l r => decide (s0 ≤ mid ∧ mid ≤ s1) && checkRefTree s0 mid p0 p1 l && checkRefTree mid s1 p0 p1 r
  | .splitP mid l r => decide (p0 ≤ mid ∧ mid ≤ p1) && checkRefTree s0 s1 p0 mid l && checkRefTree s0 s1 mid p1 r
  | leaf => checkRefLeaf s0 s1 p0 p1 leaf

section RefSoundness

lemma refFits4_sound {x y z F : ℤ} {xr yr zr Fr : ℝ}
    (hfit : refFits4 x y z F = true)
    (hx0 : 0 ≤ xr) (hy0 : 0 ≤ yr) (hz0 : 0 ≤ zr)
    (hx : xr ≤ val x) (hy : yr ≤ val y) (hz : zr ≤ val z) (hF : val F ≤ Fr) :
    refNorm4 xr yr zr ≤ Fr := by
  simp only [refFits4, decide_eq_true_eq] at hfit
  have hF_nn : 0 ≤ Fr := (Fixed.val_nonneg.mpr hfit.1).trans hF
  have hle : (5 * (val x) ^ 2 + 5 * (val y) ^ 2 + 6 * (val z) ^ 2) ≤ 5 * (val F) ^ 2 := by
    have hr : ((5 * x * x + 5 * y * y + 6 * z * z : ℤ) : ℝ) ≤ ((5 * F * F : ℤ) : ℝ) := by
      exact_mod_cast hfit.2
    push_cast at hr
    unfold val
    have hdiv := div_le_div_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (U : ℝ) ^ 2)
    have heq1 : (5 * (x : ℝ) * x + 5 * y * y + 6 * z * z) / (U : ℝ) ^ 2 =
        5 * (x / U) ^ 2 + 5 * (y / U) ^ 2 + 6 * (z / U) ^ 2 := by ring
    have heq2 : (5 * (F : ℝ) * F) / (U : ℝ) ^ 2 = 5 * (F / U) ^ 2 := by ring
    linarith
  have hsq : xr ^ 2 + yr ^ 2 + 6 / 5 * zr ^ 2 ≤ Fr ^ 2 := by
    have h1 := pow_le_pow_left₀ hx0 hx 2
    have h2 := pow_le_pow_left₀ hy0 hy 2
    have h3 := pow_le_pow_left₀ hz0 hz 2
    have h4 := pow_le_pow_left₀ (Fixed.val_nonneg.mpr hfit.1) hF 2
    linarith
  unfold refNorm4
  calc (xr ^ 2 + yr ^ 2 + 6 / 5 * zr ^ 2) ^ (1 / 2 : ℝ)
      ≤ (Fr ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    _ = Fr := by rw [← Real.rpow_natCast Fr 2, ← Real.rpow_mul hF_nn]; norm_num

lemma refFits5_sound {x y z F : ℤ} {xr yr zr Fr : ℝ}
    (hfit : refFits5 x y z F = true)
    (hx0 : 0 ≤ xr) (hy0 : 0 ≤ yr) (hz0 : 0 ≤ zr)
    (hx : xr ≤ val x) (hy : yr ≤ val y) (hz : zr ≤ val z) (hF : val F ≤ Fr) :
    refNorm5 xr yr zr ≤ Fr := by
  simp only [refFits5, decide_eq_true_eq] at hfit
  obtain ⟨hx_z, hy_z, hz_z, hF_z, hineq⟩ := hfit
  have hF_nn : 0 ≤ Fr := (Fixed.val_nonneg.mpr hF_z).trans hF
  -- Key scaled identity: for u ≥ 0, u^(5/2) = u^2 * √u, and √(val n) = √n / √U!
  -- Multiply both sides by √U^5 = U^2 * √U:
  -- (val n)^(5/2) * U^(5/2) = n^2 * √n ≤ n^2 * (1 + isqrtZ n), and F^2 * isqrtZ F ≤ F^2 * √F = (val F)^(5/2) * U^(5/2)!
  have hpow_ub : ∀ n : ℤ, 0 ≤ n → (val n) ^ (5 / 2 : ℝ) * (U : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ 2 * ((1 + isqrtZ n : ℤ) : ℝ) := by
    intro n hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    have hmul : (val n) ^ (5 / 2 : ℝ) * (U : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.mul_rpow (Fixed.val_nonneg.mpr hn) Fixed.unit_pos.le]
      unfold val; rw [div_mul_cancel₀ _ Fixed.unit_pos.ne']
    rw [hmul]
    have hsplit : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
      rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hnr (by norm_num),
        Real.rpow_two, Real.sqrt_eq_rpow]
    rw [hsplit]
    have hrt : Real.sqrt (n : ℝ) ≤ ((1 + isqrtZ n : ℤ) : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by exact_mod_cast (show 0 ≤ 1 + isqrtZ n by have := isqrtZ_nonneg n; omega), ?_⟩
      have hlt := lt_isqrtZ_succ_sq hn
      have h' : (n : ℝ) < ((isqrtZ n + 1 : ℤ) : ℝ) * ((isqrtZ n + 1 : ℤ) : ℝ) := by exact_mod_cast hlt
      push_cast at h' ⊢; linarith
    exact mul_le_mul_of_nonneg_left hrt (sq_nonneg _)
  have hpow_lb : (F : ℝ) ^ 2 * ((isqrtZ F : ℤ) : ℝ) ≤ (val F) ^ (5 / 2 : ℝ) * (U : ℝ) ^ (5 / 2 : ℝ) := by
    have hFr : (0 : ℝ) ≤ F := by exact_mod_cast hF_z
    have hmul : (val F) ^ (5 / 2 : ℝ) * (U : ℝ) ^ (5 / 2 : ℝ) = (F : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.mul_rpow (Fixed.val_nonneg.mpr hF_z) Fixed.unit_pos.le]
      unfold val; rw [div_mul_cancel₀ _ Fixed.unit_pos.ne']
    rw [hmul, show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hFr (by norm_num),
      Real.rpow_two, ← Real.sqrt_eq_rpow]
    have hrt : ((isqrtZ F : ℤ) : ℝ) ≤ Real.sqrt (F : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have hsq := isqrtZ_sq_le hF_z
      have h' : ((isqrtZ F : ℤ) : ℝ) * ((isqrtZ F : ℤ) : ℝ) ≤ (F : ℝ) := by exact_mod_cast hsq
      linarith
    exact mul_le_mul_of_nonneg_left hrt (sq_nonneg _)
  have hineq_r : (x : ℝ) ^ 2 * ((1 + isqrtZ x : ℤ) : ℝ) + (y : ℝ) ^ 2 * ((1 + isqrtZ y : ℤ) : ℝ) +
      2 * ((z : ℝ) ^ 2 * ((1 + isqrtZ z : ℤ) : ℝ)) ≤ (F : ℝ) ^ 2 * ((isqrtZ F : ℤ) : ℝ) := by
    have h' : ((x * x * (1 + isqrtZ x) + y * y * (1 + isqrtZ y) + 2 * z * z * (1 + isqrtZ z) : ℤ) : ℝ) ≤
        ((F * F * isqrtZ F : ℤ) : ℝ) := by exact_mod_cast hineq
    push_cast at h' ⊢; linarith
  have hU5 : (0 : ℝ) < (U : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos Fixed.unit_pos _
  have hval_le : (val x) ^ (5 / 2 : ℝ) + (val y) ^ (5 / 2 : ℝ) + 2 * (val z) ^ (5 / 2 : ℝ) ≤ (val F) ^ (5 / 2 : ℝ) := by
    apply le_of_mul_le_mul_right _ hU5
    have hx' := hpow_ub x hx_z
    have hy' := hpow_ub y hy_z
    have hz' := hpow_ub z hz_z
    linarith
  have hreal_le : xr ^ (5 / 2 : ℝ) + yr ^ (5 / 2 : ℝ) + 2 * zr ^ (5 / 2 : ℝ) ≤ Fr ^ (5 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow hx0 hx (by norm_num : (0 : ℝ) ≤ 5 / 2)
    have h2 := Real.rpow_le_rpow hy0 hy (by norm_num : (0 : ℝ) ≤ 5 / 2)
    have h3 := Real.rpow_le_rpow hz0 hz (by norm_num : (0 : ℝ) ≤ 5 / 2)
    have h4 := Real.rpow_le_rpow (Fixed.val_nonneg.mpr hF_z) hF (by norm_num : (0 : ℝ) ≤ 5 / 2)
    linarith
  unfold refNorm5
  calc (xr ^ (5 / 2 : ℝ) + yr ^ (5 / 2 : ℝ) + 2 * zr ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ)
      ≤ (Fr ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hreal_le (by norm_num)
    _ = Fr := by rw [← Real.rpow_mul hF_nn]; norm_num

lemma refBoth4_sound {A C D H K F : ℤ} {Ar Cr Dr Br Jr e Fr : ℝ}
    (hboth : refBoth4 A C D H K F = true)
    (hA0 : 0 ≤ Ar) (hC0 : 0 ≤ Cr) (hD0 : 0 ≤ Dr) (hB0 : 0 ≤ Br) (hJ0 : 0 ≤ Jr) (he0 : 0 ≤ e)
    (hA : Ar ≤ val A) (hC : Cr ≤ val C) (hD : Dr ≤ val D)
    (hH : Br * e ^ 2 ≤ val H) (hK : Jr * e ^ 2 ≤ val K) (hF : val F ≤ Fr) :
    ∀ h k' : ℝ, 0 ≤ h → h ≤ e ^ 2 → 0 ≤ k' → k' ≤ e ^ 2 → h + k' ≤ 3 / 2 * e ^ 2 →
      refNorm4 (Ar + Br * h) (Cr + Br * k') (Dr + Jr * k') ≤ Fr := by
  simp only [refBoth4, Bool.and_eq_true] at hboth
  have hH2 : Br * (e ^ 2 / 2) ≤ val (ceilDiv H 2) := by
    have hc : val H / 2 ≤ val (ceilDiv H 2) := by simpa using le_val_ceilDiv H (by norm_num : (0 : ℤ) < 2)
    linarith
  have hK2 : Jr * (e ^ 2 / 2) ≤ val (ceilDiv K 2) := by
    have hc : val K / 2 ≤ val (ceilDiv K 2) := by simpa using le_val_ceilDiv K (by norm_num : (0 : ℤ) < 2)
    linarith
  have hveq : ∀ a b : ℤ, val (a + b) = val a + val b := fun a b => by unfold val; push_cast; ring
  have he1 : refNorm4 (Ar + Br * e ^ 2) (Cr + Br * (e ^ 2 / 2)) (Dr + Jr * (e ^ 2 / 2)) ≤ Fr :=
    refFits4_sound hboth.1 (by positivity) (by positivity) (by positivity)
      (by rw [hveq]; linarith) (by rw [hveq]; linarith) (by rw [hveq]; linarith) hF
  have he2 : refNorm4 (Ar + Br * (e ^ 2 / 2)) (Cr + Br * e ^ 2) (Dr + Jr * e ^ 2) ≤ Fr :=
    refFits4_sound hboth.2 (by positivity) (by positivity) (by positivity)
      (by rw [hveq]; linarith) (by rw [hveq]; linarith) (by rw [hveq]; linarith) hF
  intro h k' hh0 hh1 hk0 hk1 hsum
  exact refNorm4_endpoints hA0 hC0 hD0 hB0 hJ0 he0 hh0 hh1 hk0 hk1 hsum he1 he2

lemma refBoth5_sound {A C D H K F : ℤ} {Ar Cr Dr Br Jr e Fr : ℝ}
    (hboth : refBoth5 A C D H K F = true)
    (hA0 : 0 ≤ Ar) (hC0 : 0 ≤ Cr) (hD0 : 0 ≤ Dr) (hB0 : 0 ≤ Br) (hJ0 : 0 ≤ Jr) (he0 : 0 ≤ e)
    (hA : Ar ≤ val A) (hC : Cr ≤ val C) (hD : Dr ≤ val D)
    (hH : Br * e ^ 2 ≤ val H) (hK : Jr * e ^ 2 ≤ val K) (hF : val F ≤ Fr) :
    ∀ h k' : ℝ, 0 ≤ h → h ≤ e ^ 2 → 0 ≤ k' → k' ≤ e ^ 2 → h + k' ≤ 3 / 2 * e ^ 2 →
      refNorm5 (Ar + Br * h) (Cr + Br * k') (Dr + Jr * k') ≤ Fr := by
  simp only [refBoth5, Bool.and_eq_true] at hboth
  have hH2 : Br * (e ^ 2 / 2) ≤ val (ceilDiv H 2) := by
    have hc : val H / 2 ≤ val (ceilDiv H 2) := by simpa using le_val_ceilDiv H (by norm_num : (0 : ℤ) < 2)
    linarith
  have hK2 : Jr * (e ^ 2 / 2) ≤ val (ceilDiv K 2) := by
    have hc : val K / 2 ≤ val (ceilDiv K 2) := by simpa using le_val_ceilDiv K (by norm_num : (0 : ℤ) < 2)
    linarith
  have hveq : ∀ a b : ℤ, val (a + b) = val a + val b := fun a b => by unfold val; push_cast; ring
  have he1 : refNorm5 (Ar + Br * e ^ 2) (Cr + Br * (e ^ 2 / 2)) (Dr + Jr * (e ^ 2 / 2)) ≤ Fr :=
    refFits5_sound hboth.1 (by positivity) (by positivity) (by positivity)
      (by rw [hveq]; linarith) (by rw [hveq]; linarith) (by rw [hveq]; linarith) hF
  have he2 : refNorm5 (Ar + Br * (e ^ 2 / 2)) (Cr + Br * e ^ 2) (Dr + Jr * e ^ 2) ≤ Fr :=
    refFits5_sound hboth.2 (by positivity) (by positivity) (by positivity)
      (by rw [hveq]; linarith) (by rw [hveq]; linarith) (by rw [hveq]; linarith) hF
  intro h k' hh0 hh1 hk0 hk1 hsum
  exact refNorm5_endpoints hA0 hC0 hD0 hB0 hJ0 he0 hh0 hh1 hk0 hk1 hsum he1 he2

lemma checkRefSegList_cover {X Y Z B J f b : ℤ} {cur : ℕ} {ws : List (ℕ × ℕ × ℕ × ℕ)}
    (hws : checkRefSegList X Y Z B J f b cur ws = true) {j : ℕ} (hj1 : cur ≤ j) (hj2 : j ≤ 1350) :
    ∃ j0 j1 k4 k5, j0 ≤ j ∧ j ≤ j1 ∧ checkRefSeg X Y Z B J f b j0 j1 k4 k5 = true := by
  induction ws generalizing cur with
  | nil => simp only [checkRefSegList, decide_eq_true_eq] at hws; omega
  | cons seg rest ih =>
    rcases seg with ⟨j0, j1, k4, k5⟩
    simp only [checkRefSegList, Bool.and_eq_true, decide_eq_true_eq] at hws
    obtain ⟨⟨rfl, hseg⟩, hrest⟩ := hws
    rcases le_total j j1 with hle | hge
    · exact ⟨j0, j1, k4, k5, hj1, hle, hseg⟩
    · rcases eq_or_lt_of_le hge with rfl | hlt
      · exact ⟨j0, j1, k4, k5, hj1, le_rfl, hseg⟩
      · exact ih hrest (Nat.succ_le_of_lt hlt)

/-- Soundness of a single segment `(j0, j1, k4, k5)` when `x ∈ [0, 40]` lies in index `j ∈ [j0, j1]`. -/
lemma checkRefSeg_sound {X Y Z B J f b : ℤ} {Xr Yr Zr Br Jr fr br x : ℝ}
    {j0 j1 k4 k5 j : ℕ}
    (hseg : checkRefSeg X Y Z B J f b j0 j1 k4 k5 = true)
    (hj0 : j0 ≤ j) (hj1 : j ≤ j1)
    (hrj : Balance.radius x ≤ val (rTableTree.get j).1)
    (hFj : val (rTableTree.get j).2 ≤ exp (12 * TwoEnds.gain x / 5))
    (hX0 : 0 ≤ Xr) (hY0 : 0 ≤ Yr) (hZ0 : 0 ≤ Zr) (hB0 : 0 ≤ Br) (hJ0 : 0 ≤ Jr) (_hf0 : 0 ≤ fr)
    (hX : Xr ≤ val X) (hY : Yr ≤ val Y) (hZ : Zr ≤ val Z)
    (hB : Br ≤ val B) (hJ : Jr ≤ val J) (hf : fr ≤ val f) (hb : val b ≤ br)
    (hX_z : 0 ≤ X) (hY_z : 0 ≤ Y) (hZ_z : 0 ≤ Z) (hB_z : 0 ≤ B) (hJ_z : 0 ≤ J) (hf_z : 0 ≤ f)
    (hbr : br ≤ Balance.radius x) :
    (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ (Balance.radius x - br) ^ 2 →
      0 ≤ k' → k' ≤ (Balance.radius x - br) ^ 2 → h + k' ≤ 3 / 2 * (Balance.radius x - br) ^ 2 →
      exp (l * fr) * refNorm4 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
        (Zr * exp (-(4 / 5 * l)) + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5)) ∧
    (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ (Balance.radius x - br) ^ 2 →
      0 ≤ k' → k' ≤ (Balance.radius x - br) ^ 2 → h + k' ≤ 3 / 2 * (Balance.radius x - br) ^ 2 →
      exp (l * fr) * refNorm5 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
        (Zr * exp (-(3 / 5 * l)) + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5)) := by
  simp only [checkRefSeg, Bool.and_eq_true, decide_eq_true_eq] at hseg
  obtain ⟨⟨⟨hj01, hj1_1350, hk4_80, hk5_80, hdr_nn⟩, hok4⟩, hok5⟩ := hseg
  set e := Balance.radius x - br
  have he0 : 0 ≤ e := sub_nonneg.mpr hbr
  set F := (rTableTree.get j0).2
  set r1 := (rTableTree.get j1).1
  set dr := r1 - b
  set H := ceilDiv (B * dr * dr) (U * U)
  set K := ceilDiv (J * dr * dr) (U * U)
  have hj_1350 : j ≤ 1350 := hj1.trans hj1_1350
  have hF_le : val F ≤ exp (12 * TwoEnds.gain x / 5) :=
    (Fixed.val_le.mpr (rTable_mono hj0 hj_1350).2).trans hFj
  have hF_nn : 0 ≤ val F := by
    have hcert := rTable_cert
    simp only [checkRTable, Bool.and_eq_true, decide_eq_true_eq] at hcert
    have h0 : (rTableTree.get 0).2 = U := by rw [hcert.1]
    have hmono := (rTable_mono (i := 0) (j := j0) (Nat.zero_le _) (hj01.trans hj1_1350)).2
    exact Fixed.val_nonneg.mpr (Fixed.unit_z.le.trans (h0.ge.trans hmono))
  have hr_le : Balance.radius x ≤ val r1 :=
    hrj.trans (Fixed.val_le.mpr (rTable_mono hj1 hj1_1350).1)
  have he_le_dr : e ≤ val dr := by
    have hveq : val dr = val r1 - val b := by dsimp only [dr]; unfold val; push_cast; ring
    linarith
  have hH_ge : Br * e ^ 2 ≤ val H := by
    have h1 : Br * e ^ 2 ≤ val B * val dr ^ 2 := by
      have hdr_r := Fixed.val_nonneg.mpr hdr_nn
      have hBr_z := Fixed.val_nonneg.mpr hB_z
      exact mul_le_mul hB (pow_le_pow_left₀ he0 he_le_dr 2) (sq_nonneg _) hBr_z
    have h2 : val B * val dr ^ 2 = val (B * dr * dr) / ((U * U : ℤ) : ℝ) := by
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    exact h1.trans (h2.le.trans (le_val_ceilDiv _ (mul_pos Fixed.unit_z Fixed.unit_z)))
  have hK_ge : Jr * e ^ 2 ≤ val K := by
    have h1 : Jr * e ^ 2 ≤ val J * val dr ^ 2 := by
      have hdr_r := Fixed.val_nonneg.mpr hdr_nn
      have hJr_z := Fixed.val_nonneg.mpr hJ_z
      exact mul_le_mul hJ (pow_le_pow_left₀ he0 he_le_dr 2) (sq_nonneg _) hJr_z
    have h2 : val J * val dr ^ 2 = val (J * dr * dr) / ((U * U : ℤ) : ℝ) := by
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    exact h1.trans (h2.le.trans (le_val_ceilDiv _ (mul_pos Fixed.unit_z Fixed.unit_z)))
  have hexp_mul_le : ∀ (k : ℕ),
      val (dn F (expNegLo (ceilDiv ((k : ℤ) * f) 10))) ≤
        exp (12 * TwoEnds.gain x / 5) * exp (-(((k : ℝ) / 10) * fr)) := by
    intro k
    have hkf_nn : 0 ≤ ceilDiv ((k : ℤ) * f) 10 := by
      unfold ceilDiv; exact Int.ediv_nonneg (by nlinarith [Nat.cast_nonneg (α := ℤ) k]) (by norm_num)
    have hkf_ge : ((k : ℝ) / 10) * fr ≤ val (ceilDiv ((k : ℤ) * f) 10) := by
      have h1 : ((k : ℝ) / 10) * fr ≤ ((k : ℝ) / 10) * val f := mul_le_mul_of_nonneg_left hf (by positivity)
      have h2 : ((k : ℝ) / 10) * val f = val ((k : ℤ) * f) / (10 : ℤ) := by unfold val; push_cast; ring
      exact h1.trans (h2.le.trans (le_val_ceilDiv _ (by norm_num : (0 : ℤ) < 10)))
    have hmul_le : val (expNegLo (ceilDiv ((k : ℤ) * f) 10)) ≤ exp (-(((k : ℝ) / 10) * fr)) :=
      (expNeg_sound hkf_nn).1.trans (Real.exp_le_exp.mpr (by linarith))
    have hmul_nn : 0 ≤ val (expNegLo (ceilDiv ((k : ℤ) * f) 10)) := by
      have h0 := expLo_nonneg (-ceilDiv ((k : ℤ) * f) 10); unfold expLo at h0
      rw [ite_eq_left (by omega), neg_neg] at h0; exact Fixed.val_nonneg.mpr h0
    calc val (dn F (expNegLo (ceilDiv ((k : ℤ) * f) 10)))
        ≤ val F * val (expNegLo (ceilDiv ((k : ℤ) * f) 10)) := val_dn_le _ _
      _ ≤ exp (12 * TwoEnds.gain x / 5) * exp (-(((k : ℝ) / 10) * fr)) :=
          mul_le_mul hF_le hmul_le hmul_nn (Real.exp_pos _).le
  constructor
  · -- q = 4
    by_cases hk0 : k4 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hk0)] at hok4
      refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0' hk1 hsum => ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
      exact refBoth4_sound hok4 hX0 hY0 hZ0 hB0 hJ0 he0 hX hY hZ hH_ge hK_ge hF_le h k' hh0 hh1 hk0' hk1 hsum
    · rw [ite_eq_right (by simp [hk0])] at hok4
      set l : ℝ := (k4 : ℝ) / 10
      refine ⟨l, by positivity, fun h k' hh0 hh1 hk0' hk1 hsum => ?_⟩
      have ht := tiltRef_sound hk4_80
      have hXl : Xr * exp (-l) ≤ val (up X (tiltRefTree.get k4).1) :=
        (mul_le_mul hX ht.1 (Real.exp_pos _).le (Fixed.val_nonneg.mpr hX_z)).trans (le_val_up _ _)
      have hYl : Yr * exp (-l) ≤ val (up Y (tiltRefTree.get k4).1) :=
        (mul_le_mul hY ht.1 (Real.exp_pos _).le (Fixed.val_nonneg.mpr hY_z)).trans (le_val_up _ _)
      have hZl : Zr * exp (-(4 / 5 * l)) ≤ val (up Z (tiltRefTree.get k4).2.2) := by
        have harg : -(4 / 5 * l) = -((k4 : ℝ) * 2 / 25) := by dsimp only [l]; ring
        rw [harg]
        exact (mul_le_mul hZ ht.2.2 (Real.exp_pos _).le (Fixed.val_nonneg.mpr hZ_z)).trans (le_val_up _ _)
      have hmid := refBoth4_sound hok4 (by positivity) (by positivity) (by positivity) hB0 hJ0 he0
        hXl hYl hZl hH_ge hK_ge (hexp_mul_le k4) h k' hh0 hh1 hk0' hk1 hsum
      calc exp (l * fr) * refNorm4 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
            (Zr * exp (-(4 / 5 * l)) + Jr * k')
          ≤ exp (l * fr) * (exp (12 * TwoEnds.gain x / 5) * exp (-(l * fr))) :=
              mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le
        _ = exp (12 * TwoEnds.gain x / 5) := by
              rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · -- q = 5
    by_cases hk0 : k5 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hk0)] at hok5
      refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0' hk1 hsum => ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
      exact refBoth5_sound hok5 hX0 hY0 hZ0 hB0 hJ0 he0 hX hY hZ hH_ge hK_ge hF_le h k' hh0 hh1 hk0' hk1 hsum
    · rw [ite_eq_right (by simp [hk0])] at hok5
      set l : ℝ := (k5 : ℝ) / 10
      refine ⟨l, by positivity, fun h k' hh0 hh1 hk0' hk1 hsum => ?_⟩
      have ht := tiltRef_sound hk5_80
      have hXl : Xr * exp (-l) ≤ val (up X (tiltRefTree.get k5).1) :=
        (mul_le_mul hX ht.1 (Real.exp_pos _).le (Fixed.val_nonneg.mpr hX_z)).trans (le_val_up _ _)
      have hYl : Yr * exp (-l) ≤ val (up Y (tiltRefTree.get k5).1) :=
        (mul_le_mul hY ht.1 (Real.exp_pos _).le (Fixed.val_nonneg.mpr hY_z)).trans (le_val_up _ _)
      have hZl : Zr * exp (-(3 / 5 * l)) ≤ val (up Z (tiltRefTree.get k5).2.1) := by
        have harg : -(3 / 5 * l) = -((k5 : ℝ) * 3 / 50) := by dsimp only [l]; ring
        rw [harg]
        exact (mul_le_mul hZ ht.2.1 (Real.exp_pos _).le (Fixed.val_nonneg.mpr hZ_z)).trans (le_val_up _ _)
      have hmid := refBoth5_sound hok5 (by positivity) (by positivity) (by positivity) hB0 hJ0 he0
        hXl hYl hZl hH_ge hK_ge (hexp_mul_le k5) h k' hh0 hh1 hk0' hk1 hsum
      calc exp (l * fr) * refNorm5 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
            (Zr * exp (-(3 / 5 * l)) + Jr * k')
          ≤ exp (l * fr) * (exp (12 * TwoEnds.gain x / 5) * exp (-(l * fr))) :=
              mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le
        _ = exp (12 * TwoEnds.gain x / 5) := by
              rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Large-`x` tail (`x ≥ 40`) for `(r13)` whenever `X, Y, Z ≤ 50` and `B, J ≤ 12/10`. -/
lemma ref_large_x {Xr Yr Zr Br Jr fr br x : ℝ}
    (hx40 : 40 ≤ x) (hbr0 : 0 ≤ br) (hbr : br ≤ Balance.radius x)
    (hX0 : 0 ≤ Xr) (hY0 : 0 ≤ Yr) (hZ0 : 0 ≤ Zr) (hB0 : 0 ≤ Br) (hJ0 : 0 ≤ Jr)
    (hX50 : Xr ≤ 50) (hY50 : Yr ≤ 50) (hZ50 : Zr ≤ 50) (hB12 : Br ≤ 12 / 10) (hJ12 : Jr ≤ 12 / 10) :
    (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ (Balance.radius x - br) ^ 2 →
      0 ≤ k' → k' ≤ (Balance.radius x - br) ^ 2 → h + k' ≤ 3 / 2 * (Balance.radius x - br) ^ 2 →
      exp (l * fr) * refNorm4 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
        (Zr * exp (-(4 / 5 * l)) + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5)) ∧
    (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ (Balance.radius x - br) ^ 2 →
      0 ≤ k' → k' ≤ (Balance.radius x - br) ^ 2 → h + k' ≤ 3 / 2 * (Balance.radius x - br) ^ 2 →
      exp (l * fr) * refNorm5 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
        (Zr * exp (-(3 / 5 * l)) + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5)) := by
  have hr_le : Balance.radius x ≤ x := by unfold Balance.radius; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
  have he2 : (Balance.radius x - br) ^ 2 ≤ x ^ 2 := by nlinarith
  have hrc := rcoerce_large hx40
  set M := 50 + 12 / 10 * x ^ 2
  have hM0 : 0 ≤ M := by dsimp only [M]; positivity
  have h2M : 2 * M ≤ 4 * x ^ 2 := by dsimp only [M]; nlinarith
  constructor
  · refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0 hk1 _ => ?_⟩
    simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
    have ha : Xr + Br * h ≤ M := by dsimp only [M]; nlinarith
    have hc : Yr + Br * k' ≤ M := by dsimp only [M]; nlinarith
    have hd : Zr + Jr * k' ≤ M := by dsimp only [M]; nlinarith
    have hm := refNorm4_mono (by positivity) (by positivity) (by positivity) ha hc hd
    have hM_norm : refNorm4 M M M ≤ 2 * M := by
      unfold refNorm4
      have h1 : M ^ 2 + M ^ 2 + 6 / 5 * M ^ 2 ≤ (2 * M) ^ 2 := by nlinarith
      calc (M ^ 2 + M ^ 2 + 6 / 5 * M ^ 2) ^ (1 / 2 : ℝ)
          ≤ ((2 * M) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 2 * M := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
    linarith
  · refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0 hk1 _ => ?_⟩
    simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
    have ha : Xr + Br * h ≤ M := by dsimp only [M]; nlinarith
    have hc : Yr + Br * k' ≤ M := by dsimp only [M]; nlinarith
    have hd : Zr + Jr * k' ≤ M := by dsimp only [M]; nlinarith
    have hm := refNorm5_mono (by positivity) (by positivity) (by positivity) ha hc hd
    have hM_norm : refNorm5 M M M ≤ 2 * M := by
      unfold refNorm5
      have h1 : M ^ (5 / 2 : ℝ) + M ^ (5 / 2 : ℝ) + 2 * M ^ (5 / 2 : ℝ) ≤ (2 * M) ^ (5 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hM0]
        have h25 : (4 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
          have : (4 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
          exact le_of_sq_le_sq this (by positivity)
        nlinarith [Real.rpow_nonneg hM0 (5 / 2 : ℝ)]
      calc (M ^ (5 / 2 : ℝ) + M ^ (5 / 2 : ℝ) + 2 * M ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ)
          ≤ ((2 * M) ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 2 * M := by rw [← Real.rpow_mul (by linarith)]; norm_num
    linarith

lemma checkRefLeafCommon_sound {X Y Z B J f b : ℤ} {Xr Yr Zr Br Jr fr br x : ℝ} {leaf : RefTree}
    (hleaf : checkRefLeafCommon X Y Z B J f b leaf = true)
    (hX0 : 0 ≤ Xr) (hY0 : 0 ≤ Yr) (hZ0 : 0 ≤ Zr) (hB0 : 0 ≤ Br) (hJ0 : 0 ≤ Jr) (hf0 : 0 ≤ fr) (hb0 : 0 ≤ br)
    (hX : Xr ≤ val X) (hY : Yr ≤ val Y) (hZ : Zr ≤ val Z)
    (hB : Br ≤ val B) (hJ : Jr ≤ val J) (hf : fr ≤ val f) (hb : val b ≤ br)
    (hX_z : 0 ≤ X) (hY_z : 0 ≤ Y) (hZ_z : 0 ≤ Z) (hB_z : 0 ≤ B) (hJ_z : 0 ≤ J) (hf_z : 0 ≤ f)
    (hx : 0 ≤ x) (hbr : br ≤ Balance.radius x) :
    (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ (Balance.radius x - br) ^ 2 →
      0 ≤ k' → k' ≤ (Balance.radius x - br) ^ 2 → h + k' ≤ 3 / 2 * (Balance.radius x - br) ^ 2 →
      exp (l * fr) * refNorm4 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
        (Zr * exp (-(4 / 5 * l)) + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5)) ∧
    (∃ l : ℝ, 0 ≤ l ∧ ∀ h k' : ℝ, 0 ≤ h → h ≤ (Balance.radius x - br) ^ 2 →
      0 ≤ k' → k' ≤ (Balance.radius x - br) ^ 2 → h + k' ≤ 3 / 2 * (Balance.radius x - br) ^ 2 →
      exp (l * fr) * refNorm5 (Xr * exp (-l) + Br * h) (Yr * exp (-l) + Br * k')
        (Zr * exp (-(3 / 5 * l)) + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5)) := by
  cases leaf with
  | empty | splitS _ _ _ | splitP _ _ _ => simp [checkRefLeafCommon] at hleaf
  | easy =>
    simp only [checkRefLeafCommon, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    obtain ⟨⟨⟨⟨_, hc4⟩, hm4⟩, hc5⟩, hm5⟩ := hleaf
    have hrc := rcoerce hx
    have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
    have he0 : 0 ≤ Balance.radius x - br := sub_nonneg.mpr hbr
    have he2 : (Balance.radius x - br) ^ 2 ≤ Balance.radius x ^ 2 := by nlinarith
    have h82 : val (82 * U / 100) ≤ 82 / 100 := by
      have h := val_floor_div_le (82 * U) (by norm_num : (0 : ℤ) < 100)
      refine h.trans_eq ?_; unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    constructor
    · refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0 hk1 hsum => ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
      have hconst := refBoth4_sound hc4 hX0 hY0 hZ0 le_rfl le_rfl le_rfl hX hY hZ (by simp) (by simp) val_U.le
        0 0 le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
      simp only [mul_zero, add_zero] at hconst
      have hmov : refNorm4 (Br * h) (Br * k') (Jr * k') ≤ 82 / 100 * (Balance.radius x - br) ^ 2 := by
        rcases eq_or_lt_of_le (sq_nonneg (Balance.radius x - br)) with hez | hep
        · have hh : h = 0 := le_antisymm (hez ▸ hh1) hh0
          have hk : k' = 0 := le_antisymm (hez ▸ hk1) hk0
          rw [hh, hk, ← hez]; simp [refNorm4]
        · have h1 := refBoth4_sound hm4 le_rfl le_rfl le_rfl hB0 hJ0 (by norm_num : (0 : ℝ) ≤ 1)
            Fixed.val_zero.ge Fixed.val_zero.ge Fixed.val_zero.ge (by simpa using hB) (by simpa using hJ) h82
            (h / (Balance.radius x - br) ^ 2) (k' / (Balance.radius x - br) ^ 2)
            (div_nonneg hh0 hep.le) (by simpa using (div_le_one hep).mpr hh1)
            (div_nonneg hk0 hep.le) (by simpa using (div_le_one hep).mpr hk1)
            (by rw [one_pow, ← add_div, div_le_iff₀ hep]; linarith)
          simp only [zero_add] at h1
          have hsc := refNorm4_smul hep.le (mul_nonneg hB0 (div_nonneg hh0 hep.le))
            (mul_nonneg hB0 (div_nonneg hk0 hep.le)) (mul_nonneg hJ0 (div_nonneg hk0 hep.le))
          have ha : (Balance.radius x - br) ^ 2 * (Br * (h / (Balance.radius x - br) ^ 2)) = Br * h := by rw [mul_left_comm, mul_div_cancel₀ _ hep.ne']
          have hc : (Balance.radius x - br) ^ 2 * (Br * (k' / (Balance.radius x - br) ^ 2)) = Br * k' := by rw [mul_left_comm, mul_div_cancel₀ _ hep.ne']
          have hd : (Balance.radius x - br) ^ 2 * (Jr * (k' / (Balance.radius x - br) ^ 2)) = Jr * k' := by rw [mul_left_comm, mul_div_cancel₀ _ hep.ne']
          rw [ha, hc, hd] at hsc; rw [hsc]; nlinarith
      have htr := refNorm4_add_le hX0 hY0 hZ0 (mul_nonneg hB0 hh0) (mul_nonneg hB0 hk0) (mul_nonneg hJ0 hk0)
      nlinarith
    · refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0 hk1 hsum => ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
      have hconst := refBoth5_sound hc5 hX0 hY0 hZ0 le_rfl le_rfl le_rfl hX hY hZ (by simp) (by simp) val_U.le
        0 0 le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
      simp only [mul_zero, add_zero] at hconst
      have hmov : refNorm5 (Br * h) (Br * k') (Jr * k') ≤ 82 / 100 * (Balance.radius x - br) ^ 2 := by
        rcases eq_or_lt_of_le (sq_nonneg (Balance.radius x - br)) with hez | hep
        · have hh : h = 0 := le_antisymm (hez ▸ hh1) hh0
          have hk : k' = 0 := le_antisymm (hez ▸ hk1) hk0
          rw [hh, hk, ← hez]; simp [refNorm5]
        · have h1 := refBoth5_sound hm5 le_rfl le_rfl le_rfl hB0 hJ0 (by norm_num : (0 : ℝ) ≤ 1)
            Fixed.val_zero.ge Fixed.val_zero.ge Fixed.val_zero.ge (by simpa using hB) (by simpa using hJ) h82
            (h / (Balance.radius x - br) ^ 2) (k' / (Balance.radius x - br) ^ 2)
            (div_nonneg hh0 hep.le) (by simpa using (div_le_one hep).mpr hh1)
            (div_nonneg hk0 hep.le) (by simpa using (div_le_one hep).mpr hk1)
            (by rw [one_pow, ← add_div, div_le_iff₀ hep]; linarith)
          simp only [zero_add] at h1
          have hsc := refNorm5_smul hep.le (mul_nonneg hB0 (div_nonneg hh0 hep.le))
            (mul_nonneg hB0 (div_nonneg hk0 hep.le)) (mul_nonneg hJ0 (div_nonneg hk0 hep.le))
          have ha : (Balance.radius x - br) ^ 2 * (Br * (h / (Balance.radius x - br) ^ 2)) = Br * h := by rw [mul_left_comm, mul_div_cancel₀ _ hep.ne']
          have hc : (Balance.radius x - br) ^ 2 * (Br * (k' / (Balance.radius x - br) ^ 2)) = Br * k' := by rw [mul_left_comm, mul_div_cancel₀ _ hep.ne']
          have hd : (Balance.radius x - br) ^ 2 * (Jr * (k' / (Balance.radius x - br) ^ 2)) = Jr * k' := by rw [mul_left_comm, mul_div_cancel₀ _ hep.ne']
          rw [ha, hc, hd] at hsc; rw [hsc]; nlinarith
      have htr := refNorm5_add_le hX0 hY0 hZ0 (mul_nonneg hB0 hh0) (mul_nonneg hB0 hk0) (mul_nonneg hJ0 hk0)
      nlinarith
  | segs skip ws =>
    simp only [checkRefLeafCommon, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    obtain ⟨⟨hB12, hJ12, hX50, hY50, hZ50, hskip1351, hskip_ok⟩, hws⟩ := hleaf
    rcases le_total 40 x with hx40 | hx40
    · have h12 : val (12 * U / 10) ≤ 12 / 10 := by
        have h := val_floor_div_le (12 * U) (by norm_num : (0 : ℤ) < 10)
        refine h.trans_eq ?_; unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      have h50 : val (50 * U) = 50 := by rw [show val (50 * U) = 50 * val U by unfold val; push_cast; ring, val_U, mul_one]
      exact ref_large_x hx40 hb0 hbr hX0 hY0 hZ0 hB0 hJ0
        (hX.trans ((Fixed.val_le.mpr hX50.le).trans_eq h50))
        (hY.trans ((Fixed.val_le.mpr hY50.le).trans_eq h50))
        (hZ.trans ((Fixed.val_le.mpr hZ50.le).trans_eq h50))
        (hB.trans ((Fixed.val_le.mpr hB12.le).trans h12))
        (hJ.trans ((Fixed.val_le.mpr hJ12.le).trans h12))
    · obtain ⟨j, hj1350, hrj, hFj⟩ := rTable_cover hx hx40
      have hskip_le : skip ≤ j := by
        by_contra! hlt
        rcases hskip_ok with rfl | hlt_b
        · omega
        · have hmono := (rTable_mono (i := j) (j := skip - 1) (by omega) (by omega)).1
          have : val (rTableTree.get j).1 < val b := (Fixed.val_le.mpr hmono).trans_lt (Fixed.val_lt.mpr hlt_b)
          linarith
      obtain ⟨j0, j1, k4, k5, hj0, hj1, hseg⟩ := checkRefSegList_cover hws hskip_le hj1350
      exact checkRefSeg_sound hseg hj0 hj1 hrj hFj hX0 hY0 hZ0 hB0 hJ0 hf0 hX hY hZ hB hJ hf hb
        hX_z hY_z hZ_z hB_z hJ_z hf_z hbr

end RefSoundness

end CosetCert
end Lieb
