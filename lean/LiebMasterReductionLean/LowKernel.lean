module

public import LiebMasterReductionLean.LowSpectrum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology

def T (t : ℝ) : ℝ := t * (0.94 - t)

theorem T_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) : 0 ≤ T t := by
  unfold T; nlinarith

theorem T_mono {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 4) : T a ≤ T b := by
  unfold T; nlinarith

def F1 (x y r : ℝ) : ℝ :=
  let m := min (min x y) r
  0.47 * m ^ 2 - m ^ 3 / 3 + (min x r - m) * T m

theorem F1_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : F1 x y 0 = 0 := by
  unfold F1
  have h1 : min x 0 = 0 := min_eq_right hx
  have h2 : min (min x y) 0 = 0 := min_eq_right (le_min hx hy)
  simp [h1, h2]

theorem F1_nonneg {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    0 ≤ F1 x y r := by
  unfold F1 T
  dsimp only
  set m := min (min x y) r
  have hm0 : 0 ≤ m := le_min (le_min hx hy) hr0
  have hm1 : m ≤ 1 / 4 := (min_le_right _ _).trans hr1
  have hmx : m ≤ min x r := min_le_min (min_le_left _ _) le_rfl
  have h1 : 0 ≤ 0.47 * m ^ 2 - m ^ 3 / 3 := by nlinarith [sq_nonneg m]
  have h2 : 0 ≤ (min x r - m) * (m * (0.94 - m)) := mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem F1_step {x y p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    F1 x y q - F1 x y p ≤ (min x q - min x p) * T (min y p) + (q - p) ^ 2 := by
  rcases le_or_gt x p with hxp | hxp
  · have hxq : x ≤ q := hxp.trans hpq
    have hm1 : min (min x y) q = min x y := min_eq_left ((min_le_left _ _).trans hxq)
    have hm2 : min (min x y) p = min x y := min_eq_left ((min_le_left _ _).trans hxp)
    have hx1 : min x q = x := min_eq_left hxq
    have hx2 : min x p = x := min_eq_left hxp
    simp only [F1, hm1, hm2, hx1, hx2, sub_self, zero_mul, zero_add]
    exact sq_nonneg _
  rcases le_or_gt y p with hyp | hyp
  · have hyq : y ≤ q := hyp.trans hpq
    have hm1 : min (min x y) q = y := by
      rw [min_eq_right (hyp.trans hxp.le), min_eq_left hyq]
    have hm2 : min (min x y) p = y := by
      rw [min_eq_right (hyp.trans hxp.le), min_eq_left hyp]
    have hy1 : min y p = y := min_eq_left hyp
    simp only [F1, hm1, hm2, hy1]
    nlinarith [sq_nonneg (q - p)]
  have hm_p : min (min x y) p = p := min_eq_right (le_min hxp.le hyp.le)
  have hx_p : min x p = p := min_eq_right hxp.le
  have hy_p : min y p = p := min_eq_right hyp.le
  set x' := min x q
  set m := min (min x y) q
  have hx'p : p ≤ x' := le_min hxp.le hpq
  have hx'q : x' ≤ q := min_le_right _ _
  have hmp : p ≤ m := le_min (le_min hxp.le hyp.le) hpq
  have hmx' : m ≤ x' := min_le_min (min_le_left _ _) le_rfl
  have h1 : F1 x y p = 0.47 * p ^ 2 - p ^ 3 / 3 := by
    simp [F1, hm_p, hx_p]
  have h2 : F1 x y q = 0.47 * m ^ 2 - m ^ 3 / 3 + (x' - m) * T m := rfl
  rw [h1, h2, hx_p, hy_p]
  change 0.47 * m ^ 2 - m ^ 3 / 3 + (x' - m) * T m - (0.47 * p ^ 2 - p ^ 3 / 3) ≤
    (x' - p) * T p + (q - p) ^ 2
  unfold T
  have hid :
      (0.47 * m ^ 2 - m ^ 3 / 3 + (x' - m) * (m * (0.94 - m)) - (0.47 * p ^ 2 - p ^ 3 / 3)) -
        (x' - p) * (p * (0.94 - p)) =
      0.47 * ((m - p) * (2 * x' - m - p)) -
        (m - p) ^ 2 * (m + 2 * p) / 3 -
        (x' - m) * (m - p) * (m + p) := by
    ring
  have ha : 0 ≤ (m - p) ^ 2 * (m + 2 * p) / 3 := by nlinarith
  have hb : 0 ≤ (x' - m) * (m - p) * (m + p) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hc : (m - p) * (2 * x' - m - p) ≤ (x' - p) ^ 2 := by nlinarith [sq_nonneg (x' - m)]
  have hd : (x' - p) ^ 2 ≤ (q - p) ^ 2 := by nlinarith
  have hq0 : 0 ≤ (q - p) ^ 2 := sq_nonneg _
  linarith

theorem F1_riemann {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {N : ℕ} (hN : 0 < N) :
    2 * F1 x y (1 / 4) - 1 / (8 * (N : ℝ)) ≤
      ∑ k ∈ Finset.range N,
        2 * (min x (((k : ℝ) + 1) / (4 * N)) - min x ((k : ℝ) / (4 * N))) *
          T (min y ((k : ℝ) / (4 * N))) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g : ℕ → ℝ := fun k => 2 * F1 x y ((k : ℝ) / (4 * N))
  have htel : ∑ k ∈ Finset.range N, (g (k + 1) - g k) = g N - g 0 :=
    Finset.sum_range_sub g N
  have hg0 : g 0 = 0 := by simp [g, F1_zero hx hy]
  have hgN : g N = 2 * F1 x y (1 / 4) := by
    simp only [g]
    congr 2
    field_simp [hNp.ne']
  have hsum :
      ∑ k ∈ Finset.range N, (g (k + 1) - g k) ≤
      ∑ k ∈ Finset.range N,
        (2 * (min x (((k : ℝ) + 1) / (4 * N)) - min x ((k : ℝ) / (4 * N))) *
          T (min y ((k : ℝ) / (4 * N))) + 2 * (1 / (4 * (N : ℝ))) ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
    have hp0 : 0 ≤ (k : ℝ) / (4 * N) := by positivity
    have hpq : (k : ℝ) / (4 * N) ≤ ((k : ℝ) + 1) / (4 * N) := by
      gcongr; linarith
    have hq1 : ((k : ℝ) + 1) / (4 * N) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hle : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith
    have hstep := F1_step (x := x) (y := y) hp0 hpq
    have hdiff : ((k : ℝ) + 1) / (4 * N) - (k : ℝ) / (4 * N) = 1 / (4 * (N : ℝ)) := by
      ring
    rw [hdiff] at hstep
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    simp only [g, hcast]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have herr : (N : ℝ) * (2 * (1 / (4 * (N : ℝ))) ^ 2) = 1 / (8 * (N : ℝ)) := by
    field_simp [hNp.ne']
    ring
  rw [htel, hgN, hg0, sub_zero, herr] at hsum
  linarith

def dirKernel (x y : ℝ) : ℝ :=
  2 * F1 x y (1 / 4) + max (x - 1 / 4) 0 * T (min y (1 / 4))

def L1 (x y : ℝ) : ℝ := dirKernel x y + dirKernel y x

theorem L1_symm (x y : ℝ) : L1 x y = L1 y x := add_comm _ _

theorem dirKernel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dirKernel x y := by
  unfold dirKernel
  have h1 := F1_nonneg hx hy (by norm_num) le_rfl
  have h2 := T_nonneg (le_min hy (by norm_num)) (min_le_right _ _)
  exact add_nonneg (by linarith) (mul_nonneg (le_max_right _ _) h2)

theorem L1_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ L1 x y :=
  add_nonneg (dirKernel_nonneg hx hy) (dirKernel_nonneg hy hx)

theorem L1_small {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1 / 4) :
    L1 x y = 2 * x * y * (0.94 - x) + 2 * x ^ 3 / 3 := by
  have hx : x ≤ 1 / 4 := hxy.trans hy
  have h1 : min x (1 / 4) = x := min_eq_left hx
  have h2 : min y (1 / 4) = y := min_eq_left hy
  have h3 : min x y = x := min_eq_left hxy
  have h4 : min y x = x := min_eq_right hxy
  have h5 : max (x - 1 / 4) 0 = 0 := max_eq_right (by linarith)
  have h6 : max (y - 1 / 4) 0 = 0 := max_eq_right (by linarith)
  simp only [L1, dirKernel, F1, T, h3, h4, h1, h2, h5, h6]
  ring

theorem L1_mixed {x y : ℝ} (hx : x ≤ 1 / 4) (hy : 1 / 4 ≤ y) :
    L1 x y = x * (y + 1 / 4) * (0.94 - x) + 2 * x ^ 3 / 3 := by
  have hxy : x ≤ y := hx.trans hy
  have h1 : min x (1 / 4) = x := min_eq_left hx
  have h2 : min y (1 / 4) = 1 / 4 := min_eq_right hy
  have h3 : min x y = x := min_eq_left hxy
  have h4 : min y x = x := min_eq_right hxy
  have h5 : max (x - 1 / 4) 0 = 0 := max_eq_right (by linarith)
  have h6 : max (y - 1 / 4) 0 = y - 1 / 4 := max_eq_left (by linarith)
  simp only [L1, dirKernel, F1, T, h3, h4, h1, h2, h5, h6]
  ring

theorem L1_large {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) :
    L1 x y = 0.1725 * (x + y) + 1 / 96 := by
  have h1 : min x (1 / 4) = 1 / 4 := min_eq_right hx
  have h2 : min y (1 / 4) = 1 / 4 := min_eq_right hy
  have h3 : min (min x y) (1 / 4) = 1 / 4 := min_eq_right (le_min hx hy)
  have h4 : min (min y x) (1 / 4) = 1 / 4 := min_eq_right (le_min hy hx)
  have h5 : max (x - 1 / 4) 0 = x - 1 / 4 := max_eq_left (by linarith)
  have h6 : max (y - 1 / 4) 0 = y - 1 / 4 := max_eq_left (by linarith)
  simp only [L1, dirKernel, F1, T, h3, h4, h1, h2, h5, h6]
  ring

theorem phase2_sum {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N,
      2 * (((k : ℝ) + 1) / N - (k : ℝ) / N) * (1 - ((k : ℝ) + 1) / N) =
      1 - 1 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (k : ℕ) :
      2 * (((k : ℝ) + 1) / N - (k : ℝ) / N) * (1 - ((k : ℝ) + 1) / N) =
      2 / (N : ℝ) ^ 2 * ((N : ℝ) - 1 - k) := by
    field_simp [hNp.ne']
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hs : ∑ k ∈ Finset.range N, ((N : ℝ) - 1 - (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    clear hNp hterm hN
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show ∑ k ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - 1 - (k : ℝ)) =
          (∑ k ∈ Finset.range n, ((n : ℝ) - 1 - (k : ℝ))) + ∑ _k ∈ Finset.range n, (1 : ℝ) by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring]
      rw [ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  rw [hs]
  field_simp [hNp.ne']

end Low
end Lieb
