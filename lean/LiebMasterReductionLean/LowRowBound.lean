module

public import LiebMasterReductionLean.LowAffinity

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real

/-- Helper for the mixed case of (aA.6) on a subinterval [l, r] using a linear secant m*w + b. -/
theorem mixed_seg {h d a lam l r m b w : ℝ}
    (hlw : l ≤ w) (hwr : w ≤ r)
    (hc : 4 * d * 0.2115 ≤ m ^ 2)
    (hel : (m * l + b) ^ 2 ≤ 4 * d * (0.2115 * l ^ 2 - h ^ 2))
    (her : (m * r + b) ^ 2 ≤ 4 * d * (0.2115 * r ^ 2 - h ^ 2))
    (hmP : 0 ≤ a * w ^ 2 + (m - 2) * w + (b + 0.94 + lam)) :
    2 * w - a * w ^ 2 - 0.94 - lam ≤ 2 * √(d * (0.2115 * w ^ 2 - h ^ 2)) := by
  have hquad : (m * w + b) ^ 2 ≤ 4 * d * (0.2115 * w ^ 2 - h ^ 2) := by
    let g (t : ℝ) := 4 * d * (0.2115 * t ^ 2 - h ^ 2) - (m * t + b) ^ 2
    have hl_le : 0 ≤ g l := sub_nonneg.mpr hel
    have hr_le : 0 ≤ g r := sub_nonneg.mpr her
    have hlr : 0 ≤ r - l := by linarith
    rcases hlr.eq_or_lt with h0 | hpos
    · have hwe : w = l := by linarith
      rw [hwe]; exact hel
    have hid : (r - l) * g w =
        (r - w) * g l + (w - l) * g r +
        (r - l) * (m ^ 2 - 4 * d * 0.2115) * (w - l) * (r - w) := by
      dsimp only [g]; ring
    have hterm1 : 0 ≤ (r - w) * g l := mul_nonneg (by linarith) hl_le
    have hterm2 : 0 ≤ (w - l) * g r := mul_nonneg (by linarith) hr_le
    have hterm3 : 0 ≤ (r - l) * (m ^ 2 - 4 * d * 0.2115) * (w - l) * (r - w) :=
      mul_nonneg (mul_nonneg (mul_nonneg hlr (by linarith)) (by linarith)) (by linarith)
    have hgw : 0 ≤ g w := nonneg_of_mul_nonneg_right (by linarith) hpos
    exact sub_nonneg.mp hgw
  have hrad_nn : 0 ≤ d * (0.2115 * w ^ 2 - h ^ 2) := by nlinarith [sq_nonneg (m * w + b)]
  have hsqrt : m * w + b ≤ 2 * √(d * (0.2115 * w ^ 2 - h ^ 2)) := by
    have h1 : (m * w + b) ^ 2 ≤ (2 * √(d * (0.2115 * w ^ 2 - h ^ 2))) ^ 2 := by
      rw [mul_pow, sq_sqrt hrad_nn]; linarith
    exact le_of_sq_le_sq h1 (by positivity)
  linarith

/-- General criterion reducing (aA.6) to four elementary checks on (h, d, a, lam). -/
theorem row_kernel_of {h d a lam : ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 < a) (hlam : 0 ≤ lam)
    (hsm : 1 ≤ (1.38 + lam) * a)
    (hlg : ∀ s : ℝ, 0 ≤ s → s ≤ h - 0.1725 - d * h ^ 2 → s ^ 2 ≤ lam * (a * h ^ 2 + 1 / 96))
    (hmn : 1 ≤ (0.69 + lam) * (a + 0.2115 / (4 * h ^ 2)))
    (hmp : ∀ w : ℝ, 0 < w → 0 ≤ 2 * w - a * w ^ 2 - 0.94 - lam →
      h ^ 2 ≤ 0.2115 * w ^ 2 →
      2 * w - a * w ^ 2 - 0.94 - lam ≤ 2 * √(d * (0.2115 * w ^ 2 - h ^ 2))) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      2 * h * √(x * y) - h ^ 2 * (a + d * (x + y)) ≤ L1 x y + lam * (x * y) := by
  suffices hord : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      2 * h * √(x * y) - h ^ 2 * (a + d * (x + y)) ≤ L1 x y + lam * (x * y) by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · exact hord x y hx hxy
    · rw [mul_comm x y, add_comm x y, L1_symm]
      exact hord y x hy hyx
  intro x y hx hxy
  have hy : 0 ≤ y := hx.trans hxy
  rcases le_or_gt y (1 / 4) with hyc | hyc
  · -- Small case: x ≤ y ≤ 1/4
    rw [L1_small hxy hyc]
    have hx_le : x ≤ 1 / 4 := hxy.trans hyc
    have hL : 1.38 * (x * y) ≤ 2 * x * y * (0.94 - x) + 2 * x ^ 3 / 3 := by
      have h1 : 0 ≤ x * y := mul_nonneg hx hy
      have h2 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      nlinarith
    have hsq : 2 * h * √(x * y) ≤ (1.38 + lam) * (x * y) + a * h ^ 2 := by
      have h1 : 0 ≤ (√(1.38 + lam) * √(x * y) - √a * h) ^ 2 := sq_nonneg _
      have h2 : (√(1.38 + lam) * √(x * y) - √a * h) ^ 2 =
          (1.38 + lam) * (x * y) + a * h ^ 2 - 2 * √((1.38 + lam) * a) * h * √(x * y) := by
        have h3 : √(1.38 + lam) * √a = √((1.38 + lam) * a) :=
          (sqrt_mul (by linarith) a).symm
        calc _ = √(1.38 + lam) ^ 2 * √(x * y) ^ 2 + √a ^ 2 * h ^ 2 -
              2 * (√(1.38 + lam) * √a) * h * √(x * y) := by ring
          _ = _ := by
              rw [sq_sqrt (by linarith), sq_sqrt (mul_nonneg hx hy), sq_sqrt ha.le, h3]
      have h3 : 1 ≤ √((1.38 + lam) * a) := by
        rw [← sqrt_one]; exact sqrt_le_sqrt hsm
      have h4 : 0 ≤ h * √(x * y) := mul_nonneg hh.le (sqrt_nonneg _)
      nlinarith
    have hd_nn : 0 ≤ h ^ 2 * (d * (x + y)) := by positivity
    nlinarith
  rcases le_or_gt (1 / 4) x with hxc | hxc
  · -- Large case: 1/4 ≤ x ≤ y
    rw [L1_large hxc hyc.le]
    have hamgm : 2 * √(x * y) ≤ x + y := by
      have h1 : 0 ≤ (√x - √y) ^ 2 := sq_nonneg _
      have h2 : (√x - √y) ^ 2 = x + y - 2 * √(x * y) := by
        rw [sub_sq, sq_sqrt hx, sq_sqrt hy, mul_assoc, ← sqrt_mul hx y]; ring
      linarith
    have hcoeff : 0 ≤ 0.1725 + d * h ^ 2 := by positivity
    have hlin : 2 * (0.1725 + d * h ^ 2) * √(x * y) ≤ (0.1725 + d * h ^ 2) * (x + y) := by
      nlinarith
    rcases le_or_gt (h - 0.1725 - d * h ^ 2) 0 with hneg | hpos
    · have h4 : 0 ≤ √(x * y) := sqrt_nonneg _
      have h5 : 0 ≤ lam * (x * y) := mul_nonneg hlam (mul_nonneg hx hy)
      have h6 : 0 ≤ a * h ^ 2 := by positivity
      nlinarith
    · have hbd := hlg (h - 0.1725 - d * h ^ 2) hpos.le le_rfl
      have hsq : 2 * (h - 0.1725 - d * h ^ 2) * √(x * y) ≤
          lam * (x * y) + (a * h ^ 2 + 1 / 96) := by
        have h1 : 0 ≤ (√lam * √(x * y) - √(a * h ^ 2 + 1 / 96)) ^ 2 := sq_nonneg _
        have h2 : (√lam * √(x * y) - √(a * h ^ 2 + 1 / 96)) ^ 2 =
            lam * (x * y) + (a * h ^ 2 + 1 / 96) -
            2 * √(lam * (a * h ^ 2 + 1 / 96)) * √(x * y) := by
          have h3 : √lam * √(a * h ^ 2 + 1 / 96) = √(lam * (a * h ^ 2 + 1 / 96)) :=
            (sqrt_mul hlam _).symm
          calc _ = √lam ^ 2 * √(x * y) ^ 2 + √(a * h ^ 2 + 1 / 96) ^ 2 -
                2 * (√lam * √(a * h ^ 2 + 1 / 96)) * √(x * y) := by ring
            _ = _ := by
                rw [sq_sqrt hlam, sq_sqrt (mul_nonneg hx hy), sq_sqrt (by positivity), h3]
        have h3 : h - 0.1725 - d * h ^ 2 ≤ √(lam * (a * h ^ 2 + 1 / 96)) :=
          le_sqrt_of_sq_le hbd
        nlinarith [sqrt_nonneg (x * y)]
      nlinarith
  · -- Mixed case: 0 ≤ x < 1/4 < y
    rcases hx.eq_or_lt with rfl | hx_pos
    · rw [L1_mixed (by norm_num) hyc.le]
      simp only [zero_mul, mul_zero, sqrt_zero, zero_add, add_zero, zero_pow (by norm_num : 3 ≠ 0),
        zero_div]
      have h1 : 0 ≤ h ^ 2 * (a + d * y) := by positivity
      linarith
    rw [L1_mixed hxc.le hyc.le]
    have hxy_pos : 0 < x * y := mul_pos hx_pos (by linarith)
    let u := √(x * y)
    have hu_pos : 0 < u := sqrt_pos.mpr hxy_pos
    have hu_sq : u ^ 2 = x * y := sq_sqrt hxy_pos.le
    let w := h / u
    have hw_pos : 0 < w := div_pos hh hu_pos
    have hL_ratio : 0.94 + (0.2115 - u ^ 2) / y ≤
        (x * (y + 1 / 4) * (0.94 - x) + 2 * x ^ 3 / 3) / (x * y) := by
      have hpoly : 0.2115 ≤ (1 / 4) * (0.94 - x) + 2 * x ^ 2 / 3 := by
        nlinarith [sq_nonneg (x - 3 / 16)]
      have h1 : (x * (y + 1 / 4) * (0.94 - x) + 2 * x ^ 3 / 3) / (x * y) =
          0.94 - x + ((1 / 4) * (0.94 - x) + 2 * x ^ 2 / 3) / y := by
        field_simp [hx_pos.ne', (show 0 < y by linarith).ne']
        ring
      rw [h1]
      have hx_eq : x = u ^ 2 / y := by
        rw [hu_sq, mul_div_cancel_right₀ _ (show 0 < y by linarith).ne']
      have hdiv : 0.2115 / y ≤ ((1 / 4) * (0.94 - x) + 2 * x ^ 2 / 3) / y :=
        div_le_div_of_nonneg_right hpoly (by linarith)
      have hsub : 0.94 - x + 0.2115 / y = 0.94 + (0.2115 - u ^ 2) / y := by
        rw [hx_eq, sub_div]; ring
      linarith
    suffices hrat : 2 * w - a * w ^ 2 - d * w ^ 2 * y ≤
        0.94 + (0.2115 - u ^ 2) / y + lam by
      have h1 : 2 * w - a * w ^ 2 - d * w ^ 2 * y ≤
          (x * (y + 1 / 4) * (0.94 - x) + 2 * x ^ 3 / 3) / (x * y) + lam :=
        hrat.trans (by linarith)
      have hmul := mul_le_mul_of_nonneg_right h1 hxy_pos.le
      have hlhs : (2 * w - a * w ^ 2 - d * w ^ 2 * y) * (x * y) =
          2 * h * u - h ^ 2 * (a + d * y) := by
        dsimp only [w]
        rw [← hu_sq]
        field_simp [hu_pos.ne']
        ring
      have hrhs : ((x * (y + 1 / 4) * (0.94 - x) + 2 * x ^ 3 / 3) / (x * y) + lam) * (x * y) =
          x * (y + 1 / 4) * (0.94 - x) + 2 * x ^ 3 / 3 + lam * (x * y) := by
        rw [add_mul, div_mul_cancel₀ _ hxy_pos.ne']
      rw [hlhs, hrhs] at hmul
      have hdx : 0 ≤ h ^ 2 * d * x := by positivity
      linarith
    rcases le_or_gt 0.2115 (u ^ 2) with hu_big | hu_small
    · -- Subcase u^2 >= 0.2115: use y >= 4 u^2
      have hy_ge : 4 * u ^ 2 ≤ y := by
        rw [hu_sq]; nlinarith
      have hfrac : (0.2115 - u ^ 2) / (4 * u ^ 2) ≤ (0.2115 - u ^ 2) / y := by
        have hneg : 0 ≤ u ^ 2 - 0.2115 := sub_nonneg.mpr hu_big
        have h1 : (u ^ 2 - 0.2115) / y ≤ (u ^ 2 - 0.2115) / (4 * u ^ 2) :=
          div_le_div_of_nonneg_left hneg (by positivity) hy_ge
        linarith [show (0.2115 - u ^ 2) / y = -((u ^ 2 - 0.2115) / y) by ring,
          show (0.2115 - u ^ 2) / (4 * u ^ 2) = -((u ^ 2 - 0.2115) / (4 * u ^ 2)) by ring]
      have hfrac2 : (0.2115 - u ^ 2) / (4 * u ^ 2) = 0.2115 / (4 * h ^ 2) * w ^ 2 - 1 / 4 := by
        dsimp only [w]
        field_simp [hu_pos.ne', hh.ne']
      have hsq : 2 * w ≤ (0.69 + lam) + (a + 0.2115 / (4 * h ^ 2)) * w ^ 2 := by
        have hA : 0 ≤ a + 0.2115 / (4 * h ^ 2) := by positivity
        have h1 : 0 ≤ (√(0.69 + lam) - √(a + 0.2115 / (4 * h ^ 2)) * w) ^ 2 := sq_nonneg _
        have h2 : (√(0.69 + lam) - √(a + 0.2115 / (4 * h ^ 2)) * w) ^ 2 =
            (0.69 + lam) + (a + 0.2115 / (4 * h ^ 2)) * w ^ 2 -
            2 * √((0.69 + lam) * (a + 0.2115 / (4 * h ^ 2))) * w := by
          have h3 : √(0.69 + lam) * √(a + 0.2115 / (4 * h ^ 2)) =
              √((0.69 + lam) * (a + 0.2115 / (4 * h ^ 2))) := (sqrt_mul (by linarith) _).symm
          calc _ = √(0.69 + lam) ^ 2 + √(a + 0.2115 / (4 * h ^ 2)) ^ 2 * w ^ 2 -
                2 * (√(0.69 + lam) * √(a + 0.2115 / (4 * h ^ 2))) * w := by ring
            _ = _ := by rw [sq_sqrt (by linarith), sq_sqrt hA, h3]
        have h3 : 1 ≤ √((0.69 + lam) * (a + 0.2115 / (4 * h ^ 2))) := by
          rw [← sqrt_one]; exact sqrt_le_sqrt hmn
        nlinarith
      have hdy : 0 ≤ d * w ^ 2 * y := by positivity
      linarith
    · -- Subcase u^2 < 0.2115: AM-GM on (0.2115 - u^2)/y + d w^2 y
      have hrad_eq : ((0.2115 - u ^ 2) / y) * (d * w ^ 2 * y) = d * (0.2115 * w ^ 2 - h ^ 2) := by
        dsimp only [w]
        field_simp [hu_pos.ne', (show 0 < y by linarith).ne']
      have hamgm : 2 * √(d * (0.2115 * w ^ 2 - h ^ 2)) ≤ (0.2115 - u ^ 2) / y + d * w ^ 2 * y := by
        have h1 : 0 ≤ (0.2115 - u ^ 2) / y := div_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ d * w ^ 2 * y := by positivity
        have h3 : 0 ≤ (√((0.2115 - u ^ 2) / y) - √(d * w ^ 2 * y)) ^ 2 := sq_nonneg _
        have h4 : (√((0.2115 - u ^ 2) / y) - √(d * w ^ 2 * y)) ^ 2 =
            (0.2115 - u ^ 2) / y + d * w ^ 2 * y - 2 * √(d * (0.2115 * w ^ 2 - h ^ 2)) := by
          rw [sub_sq, sq_sqrt h1, sq_sqrt h2, mul_assoc, ← sqrt_mul h1, hrad_eq]; ring
        linarith
      rcases le_or_gt (2 * w - a * w ^ 2 - 0.94 - lam) 0 with hneg | hpos
      · linarith [sqrt_nonneg (d * (0.2115 * w ^ 2 - h ^ 2))]
      · have hw_ge : h ^ 2 ≤ 0.2115 * w ^ 2 := by
          dsimp only [w]
          rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hu_pos)]
          nlinarith
        have hbd := hmp w hw_pos hpos.le hw_ge
        linarith

/-- Helper to check the mixed positive branch on 1 segment [l, r]. -/
theorem mixed_one_seg {h d a lam l r m b : ℝ}
    (ha : 0 < a)
    (hl : 2 * l - a * l ^ 2 - 0.94 - lam ≤ 0)
    (hr : 2 * r - a * r ^ 2 - 0.94 - lam ≤ 0)
    (hlr_mid : l ≤ 1 / a ∧ 1 / a ≤ r)
    (hc : 4 * d * 0.2115 ≤ m ^ 2)
    (hel : (m * l + b) ^ 2 ≤ 4 * d * (0.2115 * l ^ 2 - h ^ 2))
    (her : (m * r + b) ^ 2 ≤ 4 * d * (0.2115 * r ^ 2 - h ^ 2))
    (hm_disc : (m - 2) ^ 2 ≤ 4 * a * (b + 0.94 + lam)) :
    ∀ w : ℝ, 0 < w → 0 ≤ 2 * w - a * w ^ 2 - 0.94 - lam →
      h ^ 2 ≤ 0.2115 * w ^ 2 →
      2 * w - a * w ^ 2 - 0.94 - lam ≤ 2 * √(d * (0.2115 * w ^ 2 - h ^ 2)) := by
  intro w _ hP _
  have hlw : l ≤ w := by
    by_contra hlt; push Not at hlt
    have h1 : (2 * w - a * w ^ 2 - 0.94 - lam) - (2 * l - a * l ^ 2 - 0.94 - lam) =
        (w - l) * (2 - a * (w + l)) := by ring
    have h2 : 0 < 2 - a * (w + l) := by
      have : a * l ≤ 1 := (le_div_iff₀ ha).mp hlr_mid.1 |> fun h => by linarith
      nlinarith
    nlinarith
  have hwr : w ≤ r := by
    by_contra hgt; push Not at hgt
    have h1 : (2 * w - a * w ^ 2 - 0.94 - lam) - (2 * r - a * r ^ 2 - 0.94 - lam) =
        (w - r) * (2 - a * (w + r)) := by ring
    have h2 : 2 - a * (w + r) < 0 := by
      have : 1 ≤ a * r := (div_le_iff₀ ha).mp hlr_mid.2 |> fun h => by linarith
      nlinarith
    nlinarith
  have hmP : 0 ≤ a * w ^ 2 + (m - 2) * w + (b + 0.94 + lam) := by
    have h1 : 4 * a * (a * w ^ 2 + (m - 2) * w + (b + 0.94 + lam)) =
        (2 * a * w + (m - 2)) ^ 2 + (4 * a * (b + 0.94 + lam) - (m - 2) ^ 2) := by ring
    nlinarith [sq_nonneg (2 * a * w + (m - 2))]
  exact mixed_seg hlw hwr hc hel her hmP

/-- Helper to check the mixed positive branch on 2 segments [l, mid] and [mid, r]. -/
theorem mixed_two_seg {h d a lam l mid r m1 b1 m2 b2 : ℝ}
    (ha : 0 < a)
    (hl : 2 * l - a * l ^ 2 - 0.94 - lam ≤ 0)
    (hr : 2 * r - a * r ^ 2 - 0.94 - lam ≤ 0)
    (hlr_mid : l ≤ 1 / a ∧ 1 / a ≤ r)
    (hc1 : 4 * d * 0.2115 ≤ m1 ^ 2)
    (hel1 : (m1 * l + b1) ^ 2 ≤ 4 * d * (0.2115 * l ^ 2 - h ^ 2))
    (her1 : (m1 * mid + b1) ^ 2 ≤ 4 * d * (0.2115 * mid ^ 2 - h ^ 2))
    (hm_disc1 : (m1 - 2) ^ 2 ≤ 4 * a * (b1 + 0.94 + lam))
    (hc2 : 4 * d * 0.2115 ≤ m2 ^ 2)
    (hel2 : (m2 * mid + b2) ^ 2 ≤ 4 * d * (0.2115 * mid ^ 2 - h ^ 2))
    (her2 : (m2 * r + b2) ^ 2 ≤ 4 * d * (0.2115 * r ^ 2 - h ^ 2))
    (hm_disc2 : (m2 - 2) ^ 2 ≤ 4 * a * (b2 + 0.94 + lam)) :
    ∀ w : ℝ, 0 < w → 0 ≤ 2 * w - a * w ^ 2 - 0.94 - lam →
      h ^ 2 ≤ 0.2115 * w ^ 2 →
      2 * w - a * w ^ 2 - 0.94 - lam ≤ 2 * √(d * (0.2115 * w ^ 2 - h ^ 2)) := by
  intro w _ hP _
  have hlw : l ≤ w := by
    by_contra hlt; push Not at hlt
    have h1 : (2 * w - a * w ^ 2 - 0.94 - lam) - (2 * l - a * l ^ 2 - 0.94 - lam) =
        (w - l) * (2 - a * (w + l)) := by ring
    have h2 : 0 < 2 - a * (w + l) := by
      have : a * l ≤ 1 := (le_div_iff₀ ha).mp hlr_mid.1 |> fun h => by linarith
      nlinarith
    nlinarith
  have hwr : w ≤ r := by
    by_contra hgt; push Not at hgt
    have h1 : (2 * w - a * w ^ 2 - 0.94 - lam) - (2 * r - a * r ^ 2 - 0.94 - lam) =
        (w - r) * (2 - a * (w + r)) := by ring
    have h2 : 2 - a * (w + r) < 0 := by
      have : 1 ≤ a * r := (div_le_iff₀ ha).mp hlr_mid.2 |> fun h => by linarith
      nlinarith
    nlinarith
  rcases le_or_gt w mid with hw1 | hw2
  · have hmP : 0 ≤ a * w ^ 2 + (m1 - 2) * w + (b1 + 0.94 + lam) := by
      have h1 : 4 * a * (a * w ^ 2 + (m1 - 2) * w + (b1 + 0.94 + lam)) =
          (2 * a * w + (m1 - 2)) ^ 2 + (4 * a * (b1 + 0.94 + lam) - (m1 - 2) ^ 2) := by ring
      have hsq : 0 ≤ (2 * a * w + (m1 - 2)) ^ 2 := sq_nonneg _
      have hprod : 0 ≤ 4 * a * (a * w ^ 2 + (m1 - 2) * w + (b1 + 0.94 + lam)) := by linarith
      exact nonneg_of_mul_nonneg_right hprod (by linarith)
    exact mixed_seg hlw hw1 hc1 hel1 her1 hmP
  · have hmP : 0 ≤ a * w ^ 2 + (m2 - 2) * w + (b2 + 0.94 + lam) := by
      have h1 : 4 * a * (a * w ^ 2 + (m2 - 2) * w + (b2 + 0.94 + lam)) =
          (2 * a * w + (m2 - 2)) ^ 2 + (4 * a * (b2 + 0.94 + lam) - (m2 - 2) ^ 2) := by ring
      have hsq : 0 ≤ (2 * a * w + (m2 - 2)) ^ 2 := sq_nonneg _
      have hprod : 0 ≤ 4 * a * (a * w ^ 2 + (m2 - 2) * w + (b2 + 0.94 + lam)) := by linarith
      exact nonneg_of_mul_nonneg_right hprod (by linarith)
    exact mixed_seg hw2.le hwr hc2 hel2 her2 hmP

/-- The 11 certified rows (h, d, a, lam) from Appendix B.2 (specproof). -/
structure RowParam where
  h : ℝ
  d : ℝ
  a : ℝ
  lam : ℝ

def rowList : Fin 11 → RowParam
  | 0  => ⟨0.173, 0.048, 0.875, 0⟩
  | 1  => ⟨0.180, 0.048, 0.875, 0.0010⟩
  | 2  => ⟨0.190, 0.048, 0.874, 0.0060⟩
  | 3  => ⟨0.200, 0.048, 0.872, 0.0151⟩
  | 4  => ⟨0.215, 0.044, 0.867, 0.0330⟩
  | 5  => ⟨0.230, 0.036, 0.866, 0.0560⟩
  | 6  => ⟨0.246, 0.034, 0.840, 0.0850⟩
  | 7  => ⟨0.270, 0.029, 0.825, 0.1310⟩
  | 8  => ⟨0.290, 0.024, 0.825, 0.1700⟩
  | 9  => ⟨0.320, 0.020, 0.825, 0.2250⟩
  | 10 => ⟨0.340, 0.020, 0.825, 0.2650⟩

theorem row0_small_h {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 0.173) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      2 * h * √(x * y) - h ^ 2 * (0.875 + 0.048 * (x + y)) ≤ L1 x y := by
  have h1 := row_kernel_of (h := h) (d := 0.048) (a := 0.875) (lam := 0)
    hh0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun s hs1 hs2 => by nlinarith)
    (by
      have hinv : 1 / (4 * (0.173 : ℝ) ^ 2) ≤ 1 / (4 * h ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : 0.2115 / (4 * (0.173 : ℝ) ^ 2) ≤ 0.2115 / (4 * h ^ 2) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 0.2115)
      linarith [show (1 : ℝ) ≤ (0.69 + 0) * (0.875 + 0.2115 / (4 * (0.173 : ℝ) ^ 2)) by norm_num])
    (by
      refine mixed_two_seg (l := 0.66) (mid := 1.02) (r := 1.63)
        (m1 := 0.2271) (b1 := -0.0407) (m2 := 0.2107) (b2 := -0.0239)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
        (by norm_num) (by nlinarith) (by nlinarith) (by norm_num))
  intro x y hx hy
  simpa using h1 x y hx hy

theorem row_valid (idx : Fin 11) :
    let r := rowList idx
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      2 * r.h * √(x * y) - r.h ^ 2 * (r.a + r.d * (x + y)) ≤ L1 x y + r.lam * (x * y) := by
  fin_cases idx <;> dsimp only [rowList]
  · intro x y hx hy; simpa using row0_small_h (by norm_num) le_rfl x y hx hy
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_two_seg (l := 0.66) (mid := 1.02) (r := 1.63)
        (m1 := 0.2298) (b1 := -0.0446) (m2 := 0.2116) (b2 := -0.0261)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_two_seg (l := 0.66) (mid := 1.02) (r := 1.63)
        (m1 := 0.2339) (b1 := -0.0507) (m2 := 0.2128) (b2 := -0.0292)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 0.67) (r := 1.62) (m := 0.2229) (b := -0.0467)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 0.69) (r := 1.61) (m := 0.2167) (b := -0.0517)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 0.72) (r := 1.59) (m := 0.1989) (b := -0.0529)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_two_seg (l := 0.74) (mid := 1.02) (r := 1.64)
        (m1 := 0.2163) (b1 := -0.0734) (m2 := 0.1865) (b2 := -0.0430)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 0.79) (r := 1.63) (m := 0.1850) (b := -0.0634)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 0.86) (r := 1.57) (m := 0.1712) (b := -0.0640)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 0.97) (r := 1.46) (m := 0.1613) (b := -0.0686)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · refine row_kernel_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h1 h2 => by nlinarith) (by norm_num)
      (mixed_one_seg (l := 1.11) (r := 1.31) (m := 0.1649) (b := -0.0754)
        (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Summing (aA.6) over active eigenpairs yields (aA.7): K_{ij} ≥ 8 h t - 4(a + 2d) h^2 - lam B_{ij}. -/
theorem kernelK_lower_of_row {d b : ℕ} (P : Fin b → PairCov.Trial d)
    (hf : ∀ i, few (P i).t) (htr : ∀ i, ∑ k, (P i).t k = 4)
    {i j : Fin b} {t : ℝ}
    (ht : 4 * t ≤ ∑ k, ∑ l, overlap (P i) (P j) k l * √((P i).t k * (P j).t l))
    {h d' a lam : ℝ} (hh : 0 ≤ h) (hd' : 0 ≤ d') (ha : 0 ≤ a)
    (hrow : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      2 * h * √(x * y) - h ^ 2 * (a + d' * (x + y)) ≤ L1 x y + lam * (x * y)) :
    8 * h * t - 4 * (a + 2 * d') * h ^ 2 - lam * ((P i).T * (P j).T).trace.re ≤
      kernelK P i j := by
  let S := Finset.univ.filter fun k : Fin d => (P i).t k ≠ 0
  let T' := Finset.univ.filter fun l : Fin d => (P j).t l ≠ 0
  have hScard : (S.card : ℝ) ≤ 4 := by exact_mod_cast hf i
  have hsum_ov : ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l ≤ 4 := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun k _ => ?_).trans ?_
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T')
        (fun l _ _ => overlap_nn _ _ _ _)).trans_eq (overlap_row_sum (P i) (P j) k)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hScard
  have hsum_xy : ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * ((P i).t k + (P j).t l) ≤ 8 := by
    have hle : ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * ((P i).t k + (P j).t l) ≤
        ∑ k : Fin d, ∑ l : Fin d, overlap (P i) (P j) k l * ((P i).t k + (P j).t l) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun k _ _ => Finset.sum_nonneg fun l _ =>
          mul_nonneg (overlap_nn _ _ _ _) (add_nonneg ((P i).nn k) ((P j).nn l)))
        |> fun h1 => (Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T')
            (fun l _ _ => mul_nonneg (overlap_nn _ _ _ _)
              (add_nonneg ((P i).nn k) ((P j).nn l)))).trans h1
    refine hle.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin d, ∑ l : Fin d, overlap (P i) (P j) k l * (P i).t k = 4 := by
      have hr (k : Fin d) : ∑ l : Fin d, overlap (P i) (P j) k l * (P i).t k = (P i).t k := by
        rw [← Finset.sum_mul, overlap_row_sum, one_mul]
      simp_rw [hr]; exact htr i
    have h2 : ∑ k : Fin d, ∑ l : Fin d, overlap (P i) (P j) k l * (P j).t l = 4 := by
      rw [Finset.sum_comm]
      have hc (l : Fin d) : ∑ k : Fin d, overlap (P i) (P j) k l * (P j).t l = (P j).t l := by
        rw [← Finset.sum_mul, overlap_col_sum, one_mul]
      simp_rw [hc]; exact htr j
    rw [h1, h2]; norm_num
  have hsqrt_supp :
      ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * √((P i).t k * (P j).t l) =
      ∑ k : Fin d, ∑ l : Fin d, overlap (P i) (P j) k l * √((P i).t k * (P j).t l) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T')]
      intro l _ hl
      have h0 : (P j).t l = 0 := by simpa [T'] using hl
      simp [h0]
    · intro k _ hk
      have h0 : (P i).t k = 0 := by simpa [S] using hk
      refine Finset.sum_eq_zero fun l _ => by simp [h0]
  have hB_eq : ((P i).T * (P j).T).trace.re =
      ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * ((P i).t k * (P j).t l) := by
    rw [PairCov.Trial.T, PairCov.Trial.T, trace_mat_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T')]
      · refine Finset.sum_congr rfl fun l _ => by ring
      · intro l _ hl
        have h0 : (P j).t l = 0 := by simpa [T'] using hl
        simp [h0]
    · intro k _ hk
      have h0 : (P i).t k = 0 := by simpa [S] using hk
      refine Finset.sum_eq_zero fun l _ => by simp [h0]
  have hK_ge : ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * L1 ((P i).t k) ((P j).t l) ≤
      kernelK P i j := by
    unfold kernelK
    refine (Finset.sum_le_sum fun k _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T')
        (fun l _ _ => mul_nonneg (overlap_nn _ _ _ _) (L1_nonneg ((P i).nn k) ((P j).nn l)))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun k _ _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (overlap_nn _ _ _ _) (L1_nonneg ((P i).nn k) ((P j).nn l)))
  have hsum_row :
      ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l *
        (2 * h * √((P i).t k * (P j).t l) - h ^ 2 * (a + d' * ((P i).t k + (P j).t l))) ≤
      ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l *
        (L1 ((P i).t k) ((P j).t l) + lam * ((P i).t k * (P j).t l)) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hrow _ _ ((P i).nn k) ((P j).nn l)) (overlap_nn _ _ _ _)
  have hlhs_expand :
      ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l *
        (2 * h * √((P i).t k * (P j).t l) - h ^ 2 * (a + d' * ((P i).t k + (P j).t l))) =
      2 * h * (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * √((P i).t k * (P j).t l)) -
      h ^ 2 * a * (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l) -
      h ^ 2 * d' * (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * ((P i).t k + (P j).t l)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hrhs_expand :
      ∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l *
        (L1 ((P i).t k) ((P j).t l) + lam * ((P i).t k * (P j).t l)) =
      (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * L1 ((P i).t k) ((P j).t l)) +
      lam * (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * ((P i).t k * (P j).t l)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hlhs_expand, hrhs_expand, hsqrt_supp, ← hB_eq] at hsum_row
  have h1 : 8 * h * t ≤ 2 * h * ∑ k, ∑ l, overlap (P i) (P j) k l * √((P i).t k * (P j).t l) := by
    nlinarith
  have h2 : h ^ 2 * a * (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l) ≤ 4 * a * h ^ 2 := by
    have : 0 ≤ h ^ 2 * a := by positivity
    nlinarith
  have h3 : h ^ 2 * d' * (∑ k ∈ S, ∑ l ∈ T', overlap (P i) (P j) k l * ((P i).t k + (P j).t l)) ≤
      8 * d' * h ^ 2 := by
    have : 0 ≤ h ^ 2 * d' := by positivity
    nlinarith
  linarith

/-- For t ≤ 0.17, row 0 with h = min(0.173, t / 0.971) yields K_{ij} ≥ 2 * 2.059 * t^2. -/
theorem kernelK_small_t {d b : ℕ} (P : Fin b → PairCov.Trial d)
    (hf : ∀ i, few (P i).t) (htr : ∀ i, ∑ k, (P i).t k = 4)
    {i j : Fin b} {t : ℝ} (ht0 : 0 ≤ t) (ht17 : t ≤ 0.17)
    (ht : 4 * t ≤ ∑ k, ∑ l, overlap (P i) (P j) k l * √((P i).t k * (P j).t l)) :
    2 * 2.059 * t ^ 2 ≤ kernelK P i j := by
  rcases ht0.eq_or_lt with rfl | htp
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (overlap_nn _ _ _ _) (L1_nonneg ((P i).nn k) ((P j).nn l))
  let h := min (0.173 : ℝ) (t / 0.971)
  have hh0 : 0 < h := lt_min (by norm_num) (div_pos htp (by norm_num))
  have hh1 : h ≤ 0.173 := min_le_left _ _
  have hbd := kernelK_lower_of_row P hf htr ht (h := h) (d' := 0.048) (a := 0.875) (lam := 0)
    hh0.le (by norm_num) (by norm_num)
    (fun x y hx hy => by simpa using row0_small_h hh0 hh1 x y hx hy)
  simp only [zero_mul, sub_zero] at hbd
  refine le_trans ?_ hbd
  rcases le_or_gt (t / 0.971) 0.173 with hle | hgt
  · have heq : h = t / 0.971 := min_eq_right hle
    rw [heq]
    have hcoeff : 8 * (t / 0.971) * t - 4 * (0.875 + 2 * 0.048) * (t / 0.971) ^ 2 =
        (4 / 0.971) * t ^ 2 := by ring
    rw [hcoeff]
    have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  · have heq : h = 0.173 := min_eq_left hgt.le
    rw [heq]
    have htlo : 0.173 * 0.971 ≤ t := ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.971)).mp hgt).le
    have hprod : 0 ≤ (t - 0.173 * 0.971) * (0.17 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith

end Low
end Lieb
