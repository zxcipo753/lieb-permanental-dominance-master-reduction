module

public import LiebMasterReductionLean.FixedPoint
public import LiebMasterReductionLean.Tail
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fast kernel arithmetic for Section 6 scalar certificates (`log`, `exp(-z)`, `E₁(z)`)

Provides zero-table, zero-hint, unconditional outward-rounded integer evaluators at
scale `Fixed.unit = 10^12`:
1. `fastLogLo / fastLogHi`: exact `log (a / b)` via `Nat.log2` scaling + order-11 `atanh`
   polynomial (`~5e-11` accuracy, `O(1)` in kernel).
2. `expNegLo / expNegHi`: exact `exp (-z)` on `[0, 16]` via `1/16` scaling + order-9/10
   alternating Taylor + 4 squarings (`~6e-11` accuracy).
3. `tail_step_lower` & `tail_unit_series_lower`: zero-integral derivative proofs of the
   midpoint rule lower bound on `Tilt.tail` (`E₁(z)`) and its unit-interval alternating series.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace EdgeCert

open Fixed

abbrev U : ℤ := Fixed.unit

def dn (a b : ℤ) : ℤ := (a * b) / U
def up (a b : ℤ) : ℤ := (a * b + U - 1) / U
def ceilDiv (a b : ℤ) : ℤ := (a + b - 1) / b

lemma val_U : val U = 1 := Fixed.val_unit

lemma int_floor_div_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b :=
  (Fixed.div_bounds a hb).1

lemma int_le_ceilDiv (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((ceilDiv a b : ℤ) : ℝ) := by
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb_r]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hrem : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
    have hdiv : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Int.mul_ediv_add_emod _ _
    rw [mul_comm]; omega
  exact_mod_cast h

lemma val_dn_le (a b : ℤ) : val (dn a b) ≤ val a * val b := by
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have h1 := int_floor_div_le (a * b) Fixed.unit_z
  unfold val dn
  have h2 : (((a * b) / U : ℤ) : ℝ) / U ≤ ((a * b : ℤ) : ℝ) / U / U :=
    div_le_div_of_nonneg_right h1 hu.le
  refine h2.trans_eq ?_
  push_cast; ring

lemma le_val_up (a b : ℤ) : val a * val b ≤ val (up a b) := by
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have h1 := int_le_ceilDiv (a * b) Fixed.unit_z
  unfold ceilDiv at h1
  unfold val up
  have h2 : ((a * b : ℤ) : ℝ) / U / U ≤ (((a * b + U - 1) / U : ℤ) : ℝ) / U :=
    div_le_div_of_nonneg_right h1 hu.le
  refine Eq.trans_le ?_ h2
  push_cast; ring

lemma val_floor_div_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val (a / b) ≤ val a / b := by
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have h1 := int_floor_div_le a hb
  unfold val
  have h2 := div_le_div_of_nonneg_right h1 hu.le
  refine h2.trans_eq ?_
  ring

lemma le_val_ceilDiv (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val a / b ≤ val (ceilDiv a b) := by
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have h1 := int_le_ceilDiv a hb
  unfold val
  have h2 := div_le_div_of_nonneg_right h1 hu.le
  refine Eq.trans_le ?_ h2
  ring

lemma val_floor_ratio_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val ((a * U) / b) ≤ (a : ℝ) / b := by
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have h1 := int_floor_div_le (a * U) hb
  unfold val
  have h2 := div_le_div_of_nonneg_right h1 hu.le
  refine h2.trans_eq ?_
  push_cast; field_simp [hu.ne']

lemma le_val_ceil_ratio (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / b ≤ val (ceilDiv (a * U) b) := by
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have h1 := int_le_ceilDiv (a * U) hb
  unfold val
  have h2 := div_le_div_of_nonneg_right h1 hu.le
  refine Eq.trans_le ?_ h2
  push_cast; field_simp [hu.ne']

section FastLog

/-- Real analytic bounds for `log ((1 + t) / (1 - t))` on `[0, 1/5]` via order-11 `atanh`. -/
lemma atanh_real_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 5) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11) ≤
      log ((1 + t) / (1 - t)) ∧
    log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11) +
        (25 / 156) * t ^ 13 := by
  let poly : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)
  have hpoly_d : ∀ x : ℝ, HasDerivAt poly
      (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 + x ^ 8 + x ^ 10)) x := fun x => by
    have h := hasDerivAt_id' x
    have h3 := (h.pow 3).div_const 3
    have h5 := (h.pow 5).div_const 5
    have h7 := (h.pow 7).div_const 7
    have h9 := (h.pow 9).div_const 9
    have h11 := (h.pow 11).div_const 11
    convert (((((h.add h3).add h5).add h7).add h9).add h11).const_mul 2 using 1
    norm_num
  have hlog_d : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt (fun u => log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := fun x hx => by
    have h1 : 0 < 1 + x := by linarith [hx.1]
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have h := hasDerivAt_id' x
    have hd1 := (h.const_add 1).log h1.ne'
    have hd2 := ((hasDerivAt_const x (1 : ℝ)).sub h).log h2.ne'
    have hsub := hd1.sub hd2
    have hcongr : (fun u => log ((1 + u) / (1 - u))) =ᶠ[nhds x] (fun u => log (1 + u) - log (1 - u)) := by
      filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : -1 < x) (by linarith [hx.2] : x < 1)] with u hu
      exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
    convert hsub.congr_of_eventuallyEq hcongr using 1
    dsimp only [Pi.sub_apply]
    field_simp [h1.ne', h2.ne', (show 1 - x ^ 2 ≠ 0 by nlinarith [hx.1, hx.2])]
    ring
  have hdiff_d : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt (fun u => log ((1 + u) / (1 - u)) - poly u) (2 * x ^ 12 / (1 - x ^ 2)) x := fun x hx => by
    convert (hlog_d x hx).sub (hpoly_d x) using 1
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hden]; ring
  constructor
  · let f : ℝ → ℝ := fun u => log ((1 + u) / (1 - u)) - poly u
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 5)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
        (fun x hx => (hdiff_d x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdiff_d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx' := interior_subset hx
      rw [(hdiff_d x hx').deriv]
      exact div_nonneg (by positivity) (by nlinarith [hx'.1, hx'.2])
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    have hf0 : f 0 = 0 := by simp [f, poly]
    dsimp only [f, poly] at hle hf0 ⊢
    linarith
  · let g : ℝ → ℝ := fun u => (25 / 156) * u ^ 13 - (log ((1 + u) / (1 - u)) - poly u)
    have hgd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
        HasDerivAt g ((25 / 12) * x ^ 12 - 2 * x ^ 12 / (1 - x ^ 2)) x := fun x hx => by
      have h1 := ((hasDerivAt_id' x).pow 13).const_mul (25 / 156 : ℝ)
      convert h1.sub (hdiff_d x hx) using 1
      norm_num; ring
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 5)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
        (fun x hx => (hgd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      have hx' := interior_subset hx
      rw [(hgd x hx').deriv]
      have h1x : 24 / 25 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hpos : 0 < 1 - x ^ 2 := by linarith
      rw [sub_nonneg, div_le_iff₀ hpos]
      nlinarith [pow_nonneg hx'.1 12]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    have hg0 : g 0 = 0 := by simp [g, poly]
    dsimp only [g, poly] at hle hg0 ⊢
    linarith

def log2Lo : ℤ := 693147180400
def log2Hi : ℤ := 693147180800

lemma log2_bounds : val log2Lo ≤ log 2 ∧ log 2 ≤ val log2Hi := by
  have h1 := atanh_real_bounds (t := 1 / 5) (by norm_num) le_rfl
  have h2 := atanh_real_bounds (t := 1 / 7) (by norm_num) (by norm_num)
  have heq1 : (1 + (1 : ℝ) / 5) / (1 - 1 / 5) = 3 / 2 := by norm_num
  have heq2 : (1 + (1 : ℝ) / 7) / (1 - 1 / 7) = 4 / 3 := by norm_num
  rw [heq1] at h1
  rw [heq2] at h2
  have hlog2 : log 2 = log (3 / 2) + log (4 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hlog2]
  unfold val log2Lo log2Hi Fixed.unit
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Outward-rounded order-11 `atanh` polynomial on integer bracket `0 ≤ tLo ≤ tHi ≤ U / 5`. -/
def atanhLo (tLo : ℤ) : ℤ :=
  let t2 := dn tLo tLo
  let p3 := dn tLo t2
  let p5 := dn p3 t2
  let p7 := dn p5 t2
  let p9 := dn p7 t2
  let p11 := dn p9 t2
  2 * (tLo + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11)

def atanhHi (tHi : ℤ) : ℤ :=
  let t2 := up tHi tHi
  let q3 := up tHi t2
  let q5 := up q3 t2
  let q7 := up q5 t2
  let q9 := up q7 t2
  let q11 := up q9 t2
  let q13 := up q11 t2
  2 * (tHi + ceilDiv q3 3 + ceilDiv q5 5 + ceilDiv q7 7 + ceilDiv q9 9 + ceilDiv q11 11) +
    ceilDiv (25 * q13) 156

lemma atanh_int_bounds {t : ℝ} {tLo tHi : ℤ}
    (ht0 : 0 ≤ tLo) (hlo : val tLo ≤ t) (hhi : t ≤ val tHi) (ht1 : val tHi ≤ 1 / 5) :
    val (atanhLo tLo) ≤ log ((1 + t) / (1 - t)) ∧
    log ((1 + t) / (1 - t)) ≤ val (atanhHi tHi) := by
  have ht_nn : 0 ≤ t := (Fixed.val_nonneg.mpr ht0).trans hlo
  have ht_le : t ≤ 1 / 5 := hhi.trans ht1
  have hreal := atanh_real_bounds ht_nn ht_le
  have htLo_nn : 0 ≤ val tLo := Fixed.val_nonneg.mpr ht0
  have htHi_nn : 0 ≤ val tHi := ht_nn.trans hhi
  constructor
  · -- Lower bound: `atanhLo tLo ≤ poly(val tLo) ≤ poly(t) ≤ log((1+t)/(1-t))`
    let t2 := dn tLo tLo
    let p3 := dn tLo t2
    let p5 := dn p3 t2
    let p7 := dn p5 t2
    let p9 := dn p7 t2
    let p11 := dn p9 t2
    have h2 : val t2 ≤ t ^ 2 := by
      calc val t2 ≤ val tLo * val tLo := val_dn_le _ _
        _ ≤ t * t := mul_le_mul hlo hlo htLo_nn ht_nn
        _ = t ^ 2 := (sq t).symm
    have h2_nn : 0 ≤ val t2 := Fixed.val_nonneg.mpr (Int.ediv_nonneg (mul_nonneg ht0 ht0) Fixed.unit_z.le)
    have h3 : val p3 ≤ t ^ 3 := by
      calc val p3 ≤ val tLo * val t2 := val_dn_le _ _
        _ ≤ t * t ^ 2 := mul_le_mul hlo h2 h2_nn ht_nn
        _ = t ^ 3 := by ring
    have h3_nn : 0 ≤ val p3 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg ht0 (Fixed.val_nonneg.mp h2_nn)) Fixed.unit_z.le)
    have h5 : val p5 ≤ t ^ 5 := by
      calc val p5 ≤ val p3 * val t2 := val_dn_le _ _
        _ ≤ t ^ 3 * t ^ 2 := mul_le_mul h3 h2 h2_nn (pow_nonneg ht_nn 3)
        _ = t ^ 5 := by ring
    have h5_nn : 0 ≤ val p5 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg (Fixed.val_nonneg.mp h3_nn) (Fixed.val_nonneg.mp h2_nn)) Fixed.unit_z.le)
    have h7 : val p7 ≤ t ^ 7 := by
      calc val p7 ≤ val p5 * val t2 := val_dn_le _ _
        _ ≤ t ^ 5 * t ^ 2 := mul_le_mul h5 h2 h2_nn (pow_nonneg ht_nn 5)
        _ = t ^ 7 := by ring
    have h7_nn : 0 ≤ val p7 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg (Fixed.val_nonneg.mp h5_nn) (Fixed.val_nonneg.mp h2_nn)) Fixed.unit_z.le)
    have h9 : val p9 ≤ t ^ 9 := by
      calc val p9 ≤ val p7 * val t2 := val_dn_le _ _
        _ ≤ t ^ 7 * t ^ 2 := mul_le_mul h7 h2 h2_nn (pow_nonneg ht_nn 7)
        _ = t ^ 9 := by ring
    have h9_nn : 0 ≤ val p9 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg (Fixed.val_nonneg.mp h7_nn) (Fixed.val_nonneg.mp h2_nn)) Fixed.unit_z.le)
    have h11 : val p11 ≤ t ^ 11 := by
      calc val p11 ≤ val p9 * val t2 := val_dn_le _ _
        _ ≤ t ^ 9 * t ^ 2 := mul_le_mul h9 h2 h2_nn (pow_nonneg ht_nn 9)
        _ = t ^ 11 := by ring
    have hd3 : val (p3 / 3) ≤ t ^ 3 / 3 :=
      (val_floor_div_le p3 (by norm_num : (0 : ℤ) < 3)).trans (by norm_num; linarith)
    have hd5 : val (p5 / 5) ≤ t ^ 5 / 5 :=
      (val_floor_div_le p5 (by norm_num : (0 : ℤ) < 5)).trans (by norm_num; linarith)
    have hd7 : val (p7 / 7) ≤ t ^ 7 / 7 :=
      (val_floor_div_le p7 (by norm_num : (0 : ℤ) < 7)).trans (by norm_num; linarith)
    have hd9 : val (p9 / 9) ≤ t ^ 9 / 9 :=
      (val_floor_div_le p9 (by norm_num : (0 : ℤ) < 9)).trans (by norm_num; linarith)
    have hd11 : val (p11 / 11) ≤ t ^ 11 / 11 :=
      (val_floor_div_le p11 (by norm_num : (0 : ℤ) < 11)).trans (by norm_num; linarith)
    have hval_eq : val (atanhLo tLo) =
        2 * (val tLo + val (p3 / 3) + val (p5 / 5) + val (p7 / 7) + val (p9 / 9) + val (p11 / 11)) := by
      unfold atanhLo val
      dsimp only [t2, p3, p5, p7, p9, p11]
      push_cast; ring
    linarith [hreal.1]
  · -- Upper bound: `log((1+t)/(1-t)) ≤ poly(t) + (25/156)*t^13 ≤ atanhHi tHi`
    let t2 := up tHi tHi
    let q3 := up tHi t2
    let q5 := up q3 t2
    let q7 := up q5 t2
    let q9 := up q7 t2
    let q11 := up q9 t2
    let q13 := up q11 t2
    have h2 : t ^ 2 ≤ val t2 := by
      calc t ^ 2 = t * t := sq t
        _ ≤ val tHi * val tHi := mul_le_mul hhi hhi ht_nn htHi_nn
        _ ≤ val t2 := le_val_up _ _
    have h3 : t ^ 3 ≤ val q3 := by
      calc t ^ 3 = t * t ^ 2 := by ring
        _ ≤ val tHi * val t2 := mul_le_mul hhi h2 (sq_nonneg t) htHi_nn
        _ ≤ val q3 := le_val_up _ _
    have h5 : t ^ 5 ≤ val q5 := by
      calc t ^ 5 = t ^ 3 * t ^ 2 := by ring
        _ ≤ val q3 * val t2 := mul_le_mul h3 h2 (sq_nonneg t) ((pow_nonneg ht_nn 3).trans h3)
        _ ≤ val q5 := le_val_up _ _
    have h7 : t ^ 7 ≤ val q7 := by
      calc t ^ 7 = t ^ 5 * t ^ 2 := by ring
        _ ≤ val q5 * val t2 := mul_le_mul h5 h2 (sq_nonneg t) ((pow_nonneg ht_nn 5).trans h5)
        _ ≤ val q7 := le_val_up _ _
    have h9 : t ^ 9 ≤ val q9 := by
      calc t ^ 9 = t ^ 7 * t ^ 2 := by ring
        _ ≤ val q7 * val t2 := mul_le_mul h7 h2 (sq_nonneg t) ((pow_nonneg ht_nn 7).trans h7)
        _ ≤ val q9 := le_val_up _ _
    have h11 : t ^ 11 ≤ val q11 := by
      calc t ^ 11 = t ^ 9 * t ^ 2 := by ring
        _ ≤ val q9 * val t2 := mul_le_mul h9 h2 (sq_nonneg t) ((pow_nonneg ht_nn 9).trans h9)
        _ ≤ val q11 := le_val_up _ _
    have h13 : t ^ 13 ≤ val q13 := by
      calc t ^ 13 = t ^ 11 * t ^ 2 := by ring
        _ ≤ val q11 * val t2 := mul_le_mul h11 h2 (sq_nonneg t) ((pow_nonneg ht_nn 11).trans h11)
        _ ≤ val q13 := le_val_up _ _
    have hu3 : t ^ 3 / 3 ≤ val (ceilDiv q3 3) :=
      (by linarith : t ^ 3 / 3 ≤ val q3 / (3 : ℤ)).trans (le_val_ceilDiv q3 (by norm_num))
    have hu5 : t ^ 5 / 5 ≤ val (ceilDiv q5 5) :=
      (by linarith : t ^ 5 / 5 ≤ val q5 / (5 : ℤ)).trans (le_val_ceilDiv q5 (by norm_num))
    have hu7 : t ^ 7 / 7 ≤ val (ceilDiv q7 7) :=
      (by linarith : t ^ 7 / 7 ≤ val q7 / (7 : ℤ)).trans (le_val_ceilDiv q7 (by norm_num))
    have hu9 : t ^ 9 / 9 ≤ val (ceilDiv q9 9) :=
      (by linarith : t ^ 9 / 9 ≤ val q9 / (9 : ℤ)).trans (le_val_ceilDiv q9 (by norm_num))
    have hu11 : t ^ 11 / 11 ≤ val (ceilDiv q11 11) :=
      (by linarith : t ^ 11 / 11 ≤ val q11 / (11 : ℤ)).trans (le_val_ceilDiv q11 (by norm_num))
    have hu13 : (25 / 156) * t ^ 13 ≤ val (ceilDiv (25 * q13) 156) := by
      have hmul : val (25 * q13) = 25 * val q13 := by unfold val; push_cast; ring
      have h1 : (25 / 156) * t ^ 13 ≤ val (25 * q13) / (156 : ℤ) := by
        rw [hmul]; norm_num; linarith
      exact h1.trans (le_val_ceilDiv (25 * q13) (by norm_num))
    have hval_eq : val (atanhHi tHi) =
        2 * (val tHi + val (ceilDiv q3 3) + val (ceilDiv q5 5) + val (ceilDiv q7 7) +
          val (ceilDiv q9 9) + val (ceilDiv q11 11)) + val (ceilDiv (25 * q13) 156) := by
      unfold atanhHi val
      dsimp only [t2, q3, q5, q7, q9, q11, q13]
      push_cast; ring
    linarith [hreal.2]

/-- Fast unconditional outward-rounded `(lo, hi)` for `log (a / b)` (`a, b : ℕ`, `a, b > 0`). -/
def fastLogPair (a b : ℕ) : ℤ × ℤ :=
  let sa := Nat.log2 a
  let sb := Nat.log2 b
  let e0 : ℤ := (sa : ℤ) - (sb : ℤ)
  let a0 : ℤ := if sa ≥ sb then (a : ℤ) else (a : ℤ) * (2 : ℤ) ^ (sb - sa)
  let b0 : ℤ := if sa ≥ sb then (b : ℤ) * (2 : ℤ) ^ (sa - sb) else (b : ℤ)
  let (a1, b1, e1) :=
    if 7 * a0 < 5 * b0 then (2 * a0, b0, e0 - 1)
    else if 7 * a0 > 10 * b0 then (a0, 2 * b0, e0 + 1)
    else (a0, b0, e0)
  let (al, ah) :=
    if a1 ≥ b1 then
      let tLo := ((a1 - b1) * U) / (a1 + b1)
      let tHi := ceilDiv ((a1 - b1) * U) (a1 + b1)
      (atanhLo tLo, atanhHi tHi)
    else
      let tLo := ((b1 - a1) * U) / (a1 + b1)
      let tHi := ceilDiv ((b1 - a1) * U) (a1 + b1)
      (-atanhHi tHi, -atanhLo tLo)
  if e1 ≥ 0 then (al + e1 * log2Lo, ah + e1 * log2Hi)
  else (al + e1 * log2Hi, ah + e1 * log2Lo)

def fastLogLo (a b : ℕ) : ℤ := (fastLogPair a b).1
def fastLogHi (a b : ℕ) : ℤ := (fastLogPair a b).2

lemma fastLog_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    val (fastLogLo a b) ≤ log ((a : ℝ) / b) ∧ log ((a : ℝ) / b) ≤ val (fastLogHi a b) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hb_ne : b ≠ 0 := hb.ne'
  set sa := Nat.log2 a
  set sb := Nat.log2 b
  have ha_lo : 2 ^ sa ≤ a := Nat.log2_self_le ha_ne
  have ha_hi : a < 2 ^ (sa + 1) := Nat.lt_log2_self
  have hb_lo : 2 ^ sb ≤ b := Nat.log2_self_le hb_ne
  have hb_hi : b < 2 ^ (sb + 1) := Nat.lt_log2_self
  set e0 : ℤ := (sa : ℤ) - (sb : ℤ)
  set a0 : ℤ := if sa ≥ sb then (a : ℤ) else (a : ℤ) * (2 : ℤ) ^ (sb - sa)
  set b0 : ℤ := if sa ≥ sb then (b : ℤ) * (2 : ℤ) ^ (sa - sb) else (b : ℤ)
  have h0_pos : 0 < a0 ∧ 0 < b0 := by
    dsimp only [a0, b0]
    split_ifs <;> constructor <;> positivity
  have h0_range : b0 < 2 * a0 ∧ a0 < 2 * b0 := by
    dsimp only [a0, b0]
    split_ifs with hge
    · have h1 : b * 2 ^ (sa - sb) < 2 * a := by
        have hmul : b * 2 ^ (sa - sb) < 2 ^ (sb + 1) * 2 ^ (sa - sb) :=
          Nat.mul_lt_mul_of_pos_right hb_hi (by positivity)
        have hpow : 2 ^ (sb + 1) * 2 ^ (sa - sb) = 2 * 2 ^ sa := by
          rw [← pow_add, show sb + 1 + (sa - sb) = sa + 1 by omega, pow_succ']
        omega
      have h2 : a < 2 * (b * 2 ^ (sa - sb)) := by
        have hmul : 2 ^ sb * 2 ^ (sa - sb) ≤ b * 2 ^ (sa - sb) :=
          Nat.mul_le_mul_right _ hb_lo
        have hpow : 2 ^ sb * 2 ^ (sa - sb) = 2 ^ sa := by
          rw [← pow_add, show sb + (sa - sb) = sa by omega]
        have hpow2 : 2 ^ (sa + 1) = 2 * 2 ^ sa := pow_succ' 2 sa
        omega
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · have h1 : b < 2 * (a * 2 ^ (sb - sa)) := by
        have hmul : 2 ^ sa * 2 ^ (sb - sa) ≤ a * 2 ^ (sb - sa) :=
          Nat.mul_le_mul_right _ ha_lo
        have hpow : 2 ^ sa * 2 ^ (sb - sa) = 2 ^ sb := by
          rw [← pow_add, show sa + (sb - sa) = sb by omega]
        have hpow2 : 2 ^ (sb + 1) = 2 * 2 ^ sb := pow_succ' 2 sb
        omega
      have h2 : a * 2 ^ (sb - sa) < 2 * b := by
        have hmul : a * 2 ^ (sb - sa) < 2 ^ (sa + 1) * 2 ^ (sb - sa) :=
          Nat.mul_lt_mul_of_pos_right ha_hi (by positivity)
        have hpow : 2 ^ (sa + 1) * 2 ^ (sb - sa) = 2 * 2 ^ sb := by
          rw [← pow_add, show sa + 1 + (sb - sa) = sb + 1 by omega, pow_succ']
        omega
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have h0_ratio : (a : ℝ) / b = ((a0 : ℝ) / b0) * (2 : ℝ) ^ e0 := by
    dsimp only [a0, b0, e0]
    split_ifs with hge
    · have hexp : (sa : ℤ) - (sb : ℤ) = ((sa - sb : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      push_cast
      have h2ne : ((2 : ℝ) ^ (sa - sb)) ≠ 0 := by positivity
      field_simp [h2ne, (show (b : ℝ) ≠ 0 by positivity)]
    · have hexp : (sa : ℤ) - (sb : ℤ) = -((sb - sa : ℕ) : ℤ) := by omega
      rw [hexp, _root_.zpow_neg, zpow_natCast]
      push_cast
      have h2ne : ((2 : ℝ) ^ (sb - sa)) ≠ 0 := by positivity
      field_simp [h2ne, (show (b : ℝ) ≠ 0 by positivity)]
  -- Step 2: 1-step adjustment into `[5/7, 10/7]`.
  let adj : ℤ × ℤ × ℤ :=
    if 7 * a0 < 5 * b0 then (2 * a0, b0, e0 - 1)
    else if 7 * a0 > 10 * b0 then (a0, 2 * b0, e0 + 1)
    else (a0, b0, e0)
  set a1 := adj.1
  set b1 := adj.2.1
  set e1 := adj.2.2
  have h1_pos : 0 < a1 ∧ 0 < b1 := by
    dsimp only [a1, b1, adj]
    by_cases h1 : 7 * a0 < 5 * b0
    · rw [ite_eq_left h1]; dsimp only; omega
    · rw [ite_eq_right h1]
      by_cases h2 : 7 * a0 > 10 * b0
      · rw [ite_eq_left h2]; dsimp only; omega
      · rw [ite_eq_right h2]; dsimp only; omega
  have h1_band : 5 * b1 ≤ 7 * a1 ∧ 7 * a1 ≤ 10 * b1 := by
    dsimp only [a1, b1, adj]
    by_cases h1 : 7 * a0 < 5 * b0
    · rw [ite_eq_left h1]; dsimp only; omega
    · rw [ite_eq_right h1]
      by_cases h2 : 7 * a0 > 10 * b0
      · rw [ite_eq_left h2]; dsimp only; omega
      · rw [ite_eq_right h2]; dsimp only; omega
  have h1_ratio : (a : ℝ) / b = ((a1 : ℝ) / b1) * (2 : ℝ) ^ e1 := by
    rw [h0_ratio]
    dsimp only [a1, b1, e1, adj]
    by_cases h1 : 7 * a0 < 5 * b0
    · rw [ite_eq_left h1]; dsimp only
      conv_rhs => rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [Int.cast_mul, Int.cast_ofNat]; ring
    · rw [ite_eq_right h1]
      by_cases h2 : 7 * a0 > 10 * b0
      · rw [ite_eq_left h2]; dsimp only
        conv_rhs => rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        rw [Int.cast_mul, Int.cast_ofNat]; ring
      · rw [ite_eq_right h2]
  have hlog_split : log ((a : ℝ) / b) = log ((a1 : ℝ) / b1) + (e1 : ℝ) * log 2 := by
    rw [h1_ratio, Real.log_mul (div_pos (by exact_mod_cast h1_pos.1) (by exact_mod_cast h1_pos.2)).ne'
      (zpow_pos (by norm_num : (0 : ℝ) < 2) e1).ne', Real.log_zpow]
  -- Step 3: bound `log (a1 / b1)` via `atanh_int_bounds`.
  let alah :=
    if a1 ≥ b1 then
      let tLo := ((a1 - b1) * U) / (a1 + b1)
      let tHi := ceilDiv ((a1 - b1) * U) (a1 + b1)
      (atanhLo tLo, atanhHi tHi)
    else
      let tLo := ((b1 - a1) * U) / (a1 + b1)
      let tHi := ceilDiv ((b1 - a1) * U) (a1 + b1)
      (-atanhHi tHi, -atanhLo tLo)
  have hab_pos : 0 < a1 + b1 := by omega
  have hal_ah : val alah.1 ≤ log ((a1 : ℝ) / b1) ∧ log ((a1 : ℝ) / b1) ≤ val alah.2 := by
    dsimp only [alah]
    split_ifs with hge
    · set t : ℝ := ((a1 - b1 : ℤ) : ℝ) / (a1 + b1 : ℤ)
      have ht_lo : val (((a1 - b1) * U) / (a1 + b1)) ≤ t := val_floor_ratio_le (a1 - b1) hab_pos
      have ht_hi : t ≤ val (ceilDiv ((a1 - b1) * U) (a1 + b1)) := le_val_ceil_ratio (a1 - b1) hab_pos
      have htLo_nn : 0 ≤ ((a1 - b1) * U) / (a1 + b1) :=
        Int.ediv_nonneg (mul_nonneg (by omega) Fixed.unit_z.le) hab_pos.le
      have htHi_le : val (ceilDiv ((a1 - b1) * U) (a1 + b1)) ≤ 1 / 5 := by
        -- `a1 - b1 ≤ (3/17) * (a1 + b1)`, so `(a1 - b1) * U + (a1 + b1) - 1 ≤ (U / 5) * (a1 + b1)`!
        have hstep : 5 * ceilDiv ((a1 - b1) * U) (a1 + b1) ≤ U := by
          unfold ceilDiv
          have hq : ((a1 - b1) * U + (a1 + b1) - 1) / (a1 + b1) ≤ 200000000000 := by
            rw [Int.ediv_le_iff_le_mul hab_pos]
            have h17 : 17 * (a1 - b1) ≤ 3 * (a1 + b1) := by omega
            change (a1 - b1) * 1000000000000 + (a1 + b1) - 1 < 200000000000 * (a1 + b1) + (a1 + b1)
            omega
          change 5 * (((a1 - b1) * U + (a1 + b1) - 1) / (a1 + b1)) ≤ 1000000000000
          omega
        unfold val
        rw [div_le_div_iff₀ Fixed.unit_pos (by norm_num : (0 : ℝ) < 5)]
        exact_mod_cast (by linarith : ceilDiv ((a1 - b1) * U) (a1 + b1) * 5 ≤ 1 * U)
      have hrat : (1 + t) / (1 - t) = (a1 : ℝ) / b1 := by
        dsimp only [t]; push_cast
        have h1 : (a1 : ℝ) + b1 ≠ 0 := by exact_mod_cast hab_pos.ne'
        have h2 : (b1 : ℝ) ≠ 0 := by exact_mod_cast h1_pos.2.ne'
        field_simp [h1, h2]; ring
      have hbnd := atanh_int_bounds htLo_nn ht_lo ht_hi htHi_le
      rwa [hrat] at hbnd
    · set t : ℝ := ((b1 - a1 : ℤ) : ℝ) / (a1 + b1 : ℤ)
      have ht_lo : val (((b1 - a1) * U) / (a1 + b1)) ≤ t := val_floor_ratio_le (b1 - a1) hab_pos
      have ht_hi : t ≤ val (ceilDiv ((b1 - a1) * U) (a1 + b1)) := le_val_ceil_ratio (b1 - a1) hab_pos
      have htLo_nn : 0 ≤ ((b1 - a1) * U) / (a1 + b1) :=
        Int.ediv_nonneg (mul_nonneg (by omega) Fixed.unit_z.le) hab_pos.le
      have htHi_le : val (ceilDiv ((b1 - a1) * U) (a1 + b1)) ≤ 1 / 5 := by
        have hstep : 5 * ceilDiv ((b1 - a1) * U) (a1 + b1) ≤ U := by
          unfold ceilDiv
          have hq : ((b1 - a1) * U + (a1 + b1) - 1) / (a1 + b1) ≤ 200000000000 := by
            rw [Int.ediv_le_iff_le_mul hab_pos]
            have h12 : 6 * (b1 - a1) ≤ a1 + b1 := by omega
            change (b1 - a1) * 1000000000000 + (a1 + b1) - 1 < 200000000000 * (a1 + b1) + (a1 + b1)
            omega
          change 5 * (((b1 - a1) * U + (a1 + b1) - 1) / (a1 + b1)) ≤ 1000000000000
          omega
        unfold val
        rw [div_le_div_iff₀ Fixed.unit_pos (by norm_num : (0 : ℝ) < 5)]
        exact_mod_cast (by linarith : ceilDiv ((b1 - a1) * U) (a1 + b1) * 5 ≤ 1 * U)
      have hrat : (1 + t) / (1 - t) = (b1 : ℝ) / a1 := by
        dsimp only [t]; push_cast
        have h1 : (a1 : ℝ) + b1 ≠ 0 := by exact_mod_cast hab_pos.ne'
        have h2 : (a1 : ℝ) ≠ 0 := by exact_mod_cast h1_pos.1.ne'
        field_simp [h1, h2]
        rw [show (a1 : ℝ) + b1 + (b1 - a1) = 2 * b1 by ring,
            show (a1 : ℝ) + b1 - (b1 - a1) = 2 * a1 by ring]
        field_simp [h2]
      have hbnd := atanh_int_bounds htLo_nn ht_lo ht_hi htHi_le
      rw [hrat] at hbnd
      have hinv : log ((a1 : ℝ) / b1) = -log ((b1 : ℝ) / a1) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      have hn1 : val (-atanhHi (ceilDiv ((b1 - a1) * U) (a1 + b1))) =
          -val (atanhHi (ceilDiv ((b1 - a1) * U) (a1 + b1))) := by rw [val, val, Int.cast_neg, neg_div]
      have hn2 : val (-atanhLo (((b1 - a1) * U) / (a1 + b1))) =
          -val (atanhLo (((b1 - a1) * U) / (a1 + b1))) := by rw [val, val, Int.cast_neg, neg_div]
      rw [hn1, hn2]
      exact ⟨neg_le_neg hbnd.2, neg_le_neg hbnd.1⟩
  -- Step 4: combine `alah` with `e1 * log 2`!
  have hl2 := log2_bounds
  have hpair : fastLogPair a b =
      if e1 ≥ 0 then (alah.1 + e1 * log2Lo, alah.2 + e1 * log2Hi)
      else (alah.1 + e1 * log2Hi, alah.2 + e1 * log2Lo) := rfl
  unfold fastLogLo fastLogHi
  rw [hpair, hlog_split]
  split_ifs with he
  · have he_r : (0 : ℝ) ≤ e1 := by exact_mod_cast he
    have hlo_e : val (alah.1 + e1 * log2Lo) = val alah.1 + (e1 : ℝ) * val log2Lo := by
      unfold val; push_cast; ring
    have hhi_e : val (alah.2 + e1 * log2Hi) = val alah.2 + (e1 : ℝ) * val log2Hi := by
      unfold val; push_cast; ring
    rw [hlo_e, hhi_e]
    exact ⟨by nlinarith [hal_ah.1, hl2.1], by nlinarith [hal_ah.2, hl2.2]⟩
  · have he_r : (e1 : ℝ) ≤ 0 := by exact_mod_cast (show e1 ≤ 0 by omega)
    have hlo_e : val (alah.1 + e1 * log2Hi) = val alah.1 + (e1 : ℝ) * val log2Hi := by
      unfold val; push_cast; ring
    have hhi_e : val (alah.2 + e1 * log2Lo) = val alah.2 + (e1 : ℝ) * val log2Lo := by
      unfold val; push_cast; ring
    rw [hlo_e, hhi_e]
    exact ⟨by nlinarith [hal_ah.1, hl2.2], by nlinarith [hal_ah.2, hl2.1]⟩

end FastLog

section FastExpNeg

/-- Alternating Taylor partial sum `∑_{k=0}^{n} (-t)^k / k!`. -/
def altExpSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (k.factorial : ℝ)

lemma altExpSum_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (altExpSum (n + 1)) (-altExpSum n t) t := by
  have hterm : ∀ k : ℕ, HasDerivAt (fun x : ℝ => (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-((-t) ^ k / (k.factorial : ℝ))) t := fun k => by
    have h1 := ((hasDerivAt_id' t).neg.pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    convert h1 using 1
    rw [Nat.factorial_succ]
    dsimp only [Pi.neg_apply]
    push_cast
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hfn : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hne, hfn]
  have hsum : altExpSum (n + 1) = fun x => 1 + ∑ k ∈ Finset.range (n + 1), (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    funext x
    unfold altExpSum
    rw [Finset.sum_range_succ', add_comm]
    simp
  rw [hsum]
  have hd := (hasDerivAt_const t (1 : ℝ)).add
    (HasDerivAt.sum (u := Finset.range (n + 1)) fun k _ => hterm k)
  convert hd using 1
  · funext x; simp
  · unfold altExpSum
    rw [zero_add, Finset.sum_neg_distrib]

/-- Alternating Taylor bracket for `exp (-t)` (`t ≥ 0`):
    odd partial sums are lower bounds, even partial sums are upper bounds. -/
lemma altExpSum_bounds : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
    (altExpSum (2 * n + 1) t ≤ exp (-t) ∧ exp (-t) ≤ altExpSum (2 * n) t) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    constructor
    · have h1 : altExpSum 1 t = 1 - t := by
        unfold altExpSum; norm_num [Finset.sum_range_succ, Nat.factorial]; ring
      rw [h1]; linarith [Real.add_one_le_exp (-t)]
    · have h0 : altExpSum 0 t = 1 := by
        unfold altExpSum; norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [h0]; exact Real.exp_le_one_iff.mpr (by linarith)
  | succ n ih =>
    intro t ht
    have hup : ∀ x : ℝ, 0 ≤ x → exp (-x) ≤ altExpSum (2 * (n + 1)) x := fun x hx => by
      let g : ℝ → ℝ := fun u => altExpSum (2 * (n + 1)) u - exp (-u)
      have hgd : ∀ u : ℝ, HasDerivAt g (exp (-u) - altExpSum (2 * n + 1) u) u := fun u => by
        have h1 : HasDerivAt (altExpSum (2 * (n + 1))) (-altExpSum (2 * n + 1) u) u := by
          simpa [show 2 * (n + 1) = (2 * n + 1) + 1 by omega] using altExpSum_deriv (2 * n + 1) u
        have h2 := (hasDerivAt_id' u).neg.exp
        convert h1.sub h2 using 1
        dsimp only [Pi.neg_apply]; ring
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hgd u).continuousAt.continuousWithinAt)
          (fun u _ => (hgd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hgd u).deriv]
            have hu0 : 0 ≤ u := (interior_subset hu)
            linarith [(ih u hu0).1])
      have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      have hg0 : g 0 = 0 := by
        dsimp only [g, altExpSum]
        rw [Finset.sum_range_succ']
        simp
      dsimp only [g] at hle hg0; linarith
    have hlo : altExpSum (2 * (n + 1) + 1) t ≤ exp (-t) := by
      let f : ℝ → ℝ := fun u => exp (-u) - altExpSum (2 * (n + 1) + 1) u
      have hfd : ∀ u : ℝ, HasDerivAt f (altExpSum (2 * (n + 1)) u - exp (-u)) u := fun u => by
        have h1 := (hasDerivAt_id' u).neg.exp
        have h2 := altExpSum_deriv (2 * (n + 1)) u
        convert h1.sub h2 using 1
        dsimp only [Pi.neg_apply]; ring
      have hmono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hfd u).continuousAt.continuousWithinAt)
          (fun u _ => (hfd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [(hfd u).deriv]
            have hu0 : 0 ≤ u := (interior_subset hu)
            linarith [hup u hu0])
      have hle := hmono (Set.mem_Ici.mpr le_rfl) ht ht
      have hf0 : f 0 = 0 := by
        dsimp only [f, altExpSum]
        rw [Finset.sum_range_succ']
        simp
      dsimp only [f] at hle hf0; linarith
    exact ⟨hlo, hup t ht⟩

/-- Integer lower/upper bounds for `exp (-t)` on `0 ≤ t ≤ 1` (order 9 / 10). -/
def expNegUnitLo (t : ℤ) : ℤ :=
  let p1 := t
  let p2l := dn p1 t; let p2h := up p1 t
  let p3l := dn p2l t; let p3h := up p2h t
  let p4l := dn p3l t; let p4h := up p3h t
  let p5l := dn p4l t; let p5h := up p4h t
  let p6l := dn p5l t; let p6h := up p5h t
  let p7l := dn p6l t; let p7h := up p6h t
  let p8l := dn p7l t; let p8h := up p7h t
  let p9h := up p8h t
  max 0 (U - p1 + p2l / 2 - ceilDiv p3h 6 + p4l / 24 - ceilDiv p5h 120 +
    p6l / 720 - ceilDiv p7h 5040 + p8l / 40320 - ceilDiv p9h 362880)

def expNegUnitHi (t : ℤ) : ℤ :=
  let p1 := t
  let p2l := dn p1 t; let p2h := up p1 t
  let p3l := dn p2l t; let p3h := up p2h t
  let p4l := dn p3l t; let p4h := up p3h t
  let p5l := dn p4l t; let p5h := up p4h t
  let p6l := dn p5l t; let p6h := up p5h t
  let p7l := dn p6l t; let p7h := up p6h t
  let p8l := dn p7l t; let p8h := up p7h t
  let p9l := dn p8l t; let p9h := up p8h t
  let p10h := up p9h t
  U - p1 + ceilDiv p2h 2 - p3l / 6 + ceilDiv p4h 24 - p5l / 120 +
    ceilDiv p6h 720 - p7l / 5040 + ceilDiv p8h 40320 - p9l / 362880 + ceilDiv p10h 3628800

lemma expNegUnit_sound {t : ℤ} (ht0 : 0 ≤ t) :
    val (expNegUnitLo t) ≤ exp (-val t) ∧ exp (-val t) ≤ val (expNegUnitHi t) := by
  have ht_nn : 0 ≤ val t := Fixed.val_nonneg.mpr ht0
  let p2l := dn t t; let p2h := up t t
  let p3l := dn p2l t; let p3h := up p2h t
  let p4l := dn p3l t; let p4h := up p3h t
  let p5l := dn p4l t; let p5h := up p4h t
  let p6l := dn p5l t; let p6h := up p5h t
  let p7l := dn p6l t; let p7h := up p6h t
  let p8l := dn p7l t; let p8h := up p7h t
  let p9l := dn p8l t; let p9h := up p8h t
  let p10h := up p9h t
  have h2l : val p2l ≤ val t ^ 2 := by rw [sq]; exact val_dn_le t t
  have h2h : val t ^ 2 ≤ val p2h := by rw [sq]; exact le_val_up t t
  have h3l : val p3l ≤ val t ^ 3 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2l ht_nn)
  have h3h : val t ^ 3 ≤ val p3h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2h ht_nn) (le_val_up _ _)
  have h4l : val p4l ≤ val t ^ 4 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h3l ht_nn)
  have h4h : val t ^ 4 ≤ val p4h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h3h ht_nn) (le_val_up _ _)
  have h5l : val p5l ≤ val t ^ 5 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h4l ht_nn)
  have h5h : val t ^ 5 ≤ val p5h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h4h ht_nn) (le_val_up _ _)
  have h6l : val p6l ≤ val t ^ 6 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h5l ht_nn)
  have h6h : val t ^ 6 ≤ val p6h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h5h ht_nn) (le_val_up _ _)
  have h7l : val p7l ≤ val t ^ 7 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h6l ht_nn)
  have h7h : val t ^ 7 ≤ val p7h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h6h ht_nn) (le_val_up _ _)
  have h8l : val p8l ≤ val t ^ 8 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h7l ht_nn)
  have h8h : val t ^ 8 ≤ val p8h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h7h ht_nn) (le_val_up _ _)
  have h9l : val p9l ≤ val t ^ 9 := (val_dn_le _ _).trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h8l ht_nn)
  have h9h : val t ^ 9 ≤ val p9h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h8h ht_nn) (le_val_up _ _)
  have h10h : val t ^ 10 ≤ val p10h := le_trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h9h ht_nn) (le_val_up _ _)
  constructor
  · have hreal := (altExpSum_bounds 4 (val t) ht_nn).1
    have hexp : altExpSum 9 (val t) =
        1 - val t + val t ^ 2 / 2 - val t ^ 3 / 6 + val t ^ 4 / 24 - val t ^ 5 / 120 +
        val t ^ 6 / 720 - val t ^ 7 / 5040 + val t ^ 8 / 40320 - val t ^ 9 / 362880 := by
      unfold altExpSum; norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hexp] at hreal
    have hd2 : val (p2l / 2) ≤ val t ^ 2 / 2 :=
      (val_floor_div_le p2l (by norm_num : (0 : ℤ) < 2)).trans (by norm_num; linarith)
    have hu3 := (by linarith : val t ^ 3 / 6 ≤ val p3h / (6 : ℤ)).trans (le_val_ceilDiv p3h (by norm_num))
    have hd4 : val (p4l / 24) ≤ val t ^ 4 / 24 :=
      (val_floor_div_le p4l (by norm_num : (0 : ℤ) < 24)).trans (by norm_num; linarith)
    have hu5 := (by linarith : val t ^ 5 / 120 ≤ val p5h / (120 : ℤ)).trans (le_val_ceilDiv p5h (by norm_num))
    have hd6 : val (p6l / 720) ≤ val t ^ 6 / 720 :=
      (val_floor_div_le p6l (by norm_num : (0 : ℤ) < 720)).trans (by norm_num; linarith)
    have hu7 := (by linarith : val t ^ 7 / 5040 ≤ val p7h / (5040 : ℤ)).trans (le_val_ceilDiv p7h (by norm_num))
    have hd8 : val (p8l / 40320) ≤ val t ^ 8 / 40320 :=
      (val_floor_div_le p8l (by norm_num : (0 : ℤ) < 40320)).trans (by norm_num; linarith)
    have hu9 := (by linarith : val t ^ 9 / 362880 ≤ val p9h / (362880 : ℤ)).trans (le_val_ceilDiv p9h (by norm_num))
    unfold expNegUnitLo
    rcases le_total 0 (U - t + p2l / 2 - ceilDiv p3h 6 + p4l / 24 - ceilDiv p5h 120 +
        p6l / 720 - ceilDiv p7h 5040 + p8l / 40320 - ceilDiv p9h 362880) with hnn | hneg
    · rw [max_eq_right hnn]
      have hveq : val (U - t + p2l / 2 - ceilDiv p3h 6 + p4l / 24 - ceilDiv p5h 120 +
          p6l / 720 - ceilDiv p7h 5040 + p8l / 40320 - ceilDiv p9h 362880) =
          1 - val t + val (p2l / 2) - val (ceilDiv p3h 6) + val (p4l / 24) - val (ceilDiv p5h 120) +
          val (p6l / 720) - val (ceilDiv p7h 5040) + val (p8l / 40320) - val (ceilDiv p9h 362880) := by
        rw [← val_U]; unfold val; push_cast; ring
      linarith
    · rw [max_eq_left hneg, Fixed.val_zero]; exact (Real.exp_pos _).le
  · have hreal := (altExpSum_bounds 5 (val t) ht_nn).2
    have hexp : altExpSum 10 (val t) =
        1 - val t + val t ^ 2 / 2 - val t ^ 3 / 6 + val t ^ 4 / 24 - val t ^ 5 / 120 +
        val t ^ 6 / 720 - val t ^ 7 / 5040 + val t ^ 8 / 40320 - val t ^ 9 / 362880 +
        val t ^ 10 / 3628800 := by
      unfold altExpSum; norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hexp] at hreal
    have hu2 := (by linarith : val t ^ 2 / 2 ≤ val p2h / (2 : ℤ)).trans (le_val_ceilDiv p2h (by norm_num))
    have hd3 : val (p3l / 6) ≤ val t ^ 3 / 6 :=
      (val_floor_div_le p3l (by norm_num : (0 : ℤ) < 6)).trans (by norm_num; linarith)
    have hu4 := (by linarith : val t ^ 4 / 24 ≤ val p4h / (24 : ℤ)).trans (le_val_ceilDiv p4h (by norm_num))
    have hd5 : val (p5l / 120) ≤ val t ^ 5 / 120 :=
      (val_floor_div_le p5l (by norm_num : (0 : ℤ) < 120)).trans (by norm_num; linarith)
    have hu6 := (by linarith : val t ^ 6 / 720 ≤ val p6h / (720 : ℤ)).trans (le_val_ceilDiv p6h (by norm_num))
    have hd7 : val (p7l / 5040) ≤ val t ^ 7 / 5040 :=
      (val_floor_div_le p7l (by norm_num : (0 : ℤ) < 5040)).trans (by norm_num; linarith)
    have hu8 := (by linarith : val t ^ 8 / 40320 ≤ val p8h / (40320 : ℤ)).trans (le_val_ceilDiv p8h (by norm_num))
    have hd9 : val (p9l / 362880) ≤ val t ^ 9 / 362880 :=
      (val_floor_div_le p9l (by norm_num : (0 : ℤ) < 362880)).trans (by norm_num; linarith)
    have hu10 := (by linarith : val t ^ 10 / 3628800 ≤ val p10h / (3628800 : ℤ)).trans (le_val_ceilDiv p10h (by norm_num))
    have hveq : val (expNegUnitHi t) =
        1 - val t + val (ceilDiv p2h 2) - val (p3l / 6) + val (ceilDiv p4h 24) - val (p5l / 120) +
        val (ceilDiv p6h 720) - val (p7l / 5040) + val (ceilDiv p8h 40320) - val (p9l / 362880) +
        val (ceilDiv p10h 3628800) := by
      unfold expNegUnitHi; rw [← val_U]; unfold val; dsimp only [p2l, p2h, p3l, p3h, p4l, p4h,
        p5l, p5h, p6l, p6h, p7l, p7h, p8l, p8h, p9l, p9h, p10h]; push_cast; ring
    linarith

/-- Integer lower/upper bounds for `exp (-val z)` for any `z ≥ 0` via `z / 16` + 4 squarings. -/
def expNegLo (z : ℤ) : ℤ :=
  let v0 := expNegUnitLo (ceilDiv z 16)
  let v1 := dn v0 v0
  let v2 := dn v1 v1
  let v3 := dn v2 v2
  dn v3 v3

def expNegHi (z : ℤ) : ℤ :=
  let v0 := expNegUnitHi (z / 16)
  let v1 := up v0 v0
  let v2 := up v1 v1
  let v3 := up v2 v2
  up v3 v3

lemma expNeg_sound {z : ℤ} (hz0 : 0 ≤ z) :
    val (expNegLo z) ≤ exp (-val z) ∧ exp (-val z) ≤ val (expNegHi z) := by
  have hpow : exp (-val z) = (exp (-val z / 16)) ^ 16 := by
    rw [← Real.exp_natCast_mul]
    congr 1; ring
  constructor
  · have ht0 : 0 ≤ ceilDiv z 16 := by unfold ceilDiv; omega
    have hle : val z / 16 ≤ val (ceilDiv z 16) := by
      simpa using le_val_ceilDiv z (by norm_num : (0 : ℤ) < 16)
    have hv0 : val (expNegUnitLo (ceilDiv z 16)) ≤ exp (-val z / 16) :=
      (expNegUnit_sound ht0).1.trans (Real.exp_le_exp.mpr (by linarith))
    have hv0_nn : 0 ≤ val (expNegUnitLo (ceilDiv z 16)) :=
      Fixed.val_nonneg.mpr (le_max_left _ _)
    let v0 := expNegUnitLo (ceilDiv z 16)
    let v1 := dn v0 v0
    let v2 := dn v1 v1
    let v3 := dn v2 v2
    have h1 : val v1 ≤ exp (-val z / 16) ^ 2 :=
      (val_dn_le v0 v0).trans (by rw [sq]; exact mul_le_mul hv0 hv0 hv0_nn (Real.exp_pos _).le)
    have h1_nn : 0 ≤ val v1 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) Fixed.unit_z.le)
    have h2 : val v2 ≤ exp (-val z / 16) ^ 4 :=
      (val_dn_le v1 v1).trans (by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact mul_le_mul h1 h1 h1_nn (by positivity))
    have h2_nn : 0 ≤ val v2 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg (Fixed.val_nonneg.mp h1_nn) (Fixed.val_nonneg.mp h1_nn)) Fixed.unit_z.le)
    have h3 : val v3 ≤ exp (-val z / 16) ^ 8 :=
      (val_dn_le v2 v2).trans (by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; exact mul_le_mul h2 h2 h2_nn (by positivity))
    have h3_nn : 0 ≤ val v3 := Fixed.val_nonneg.mpr
      (Int.ediv_nonneg (mul_nonneg (Fixed.val_nonneg.mp h2_nn) (Fixed.val_nonneg.mp h2_nn)) Fixed.unit_z.le)
    have h4 : val (dn v3 v3) ≤ exp (-val z / 16) ^ 16 :=
      (val_dn_le v3 v3).trans (by rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add]; exact mul_le_mul h3 h3 h3_nn (by positivity))
    rwa [hpow]
  · have ht0 : 0 ≤ z / 16 := Int.ediv_nonneg hz0 (by norm_num)
    have hle : val (z / 16) ≤ val z / 16 := by
      simpa using val_floor_div_le z (by norm_num : (0 : ℤ) < 16)
    have hv0 : exp (-val z / 16) ≤ val (expNegUnitHi (z / 16)) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (expNegUnit_sound ht0).2
    let v0 := expNegUnitHi (z / 16)
    let v1 := up v0 v0
    let v2 := up v1 v1
    let v3 := up v2 v2
    have he_nn : 0 ≤ exp (-val z / 16) := (Real.exp_pos _).le
    have h1 : exp (-val z / 16) ^ 2 ≤ val v1 :=
      le_trans (by rw [sq]; exact mul_le_mul hv0 hv0 he_nn (he_nn.trans hv0)) (le_val_up v0 v0)
    have h2 : exp (-val z / 16) ^ 4 ≤ val v2 :=
      le_trans (by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact mul_le_mul h1 h1 (pow_nonneg he_nn 2) ((pow_nonneg he_nn 2).trans h1)) (le_val_up v1 v1)
    have h3 : exp (-val z / 16) ^ 8 ≤ val v3 :=
      le_trans (by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add]; exact mul_le_mul h2 h2 (pow_nonneg he_nn 4) ((pow_nonneg he_nn 4).trans h2)) (le_val_up v2 v2)
    have h4 : exp (-val z / 16) ^ 16 ≤ val (up v3 v3) :=
      le_trans (by rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add]; exact mul_le_mul h3 h3 (pow_nonneg he_nn 8) ((pow_nonneg he_nn 8).trans h3)) (le_val_up v3 v3)
    rwa [hpow]

end FastExpNeg

section TailBounds

/-- `Tilt.tail` is nonnegative on `(0, ∞)`. -/
lemma tail_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ Tilt.tail y := by
  unfold Tilt.tail
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun z hz => ?_
  have hz_pos : 0 < z := hy.trans hz
  exact div_nonneg (Real.exp_pos _).le hz_pos.le

/-- `Tilt.tail` is antitone on `(0, ∞)`. -/
lemma tail_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Tilt.tail b ≤ Tilt.tail a := by
  have hanti : AntitoneOn Tilt.tail (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (Tilt.tail_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx => (Tilt.tail_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 < x := interior_subset hx
        rw [(Tilt.tail_deriv hx0).deriv]
        exact neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le hx0.le))
  exact hanti ha (ha.trans_le hab) hab

/-- Zero-integral derivative proof of the midpoint-rule lower bound on `Tilt.tail`. -/
lemma tail_step_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * Tilt.kernel ((a + b) / 2) + Tilt.tail b ≤ Tilt.tail a := by
  set m := (a + b) / 2
  set h := (b - a) / 2
  have hm : 0 < m := by dsimp only [m]; linarith
  have hh0 : 0 ≤ h := by dsimp only [h]; linarith
  have hhm : h < m := by dsimp only [m, h]; linarith
  have hkd1 : ∀ z : ℝ, 0 < z → HasDerivAt Tilt.kernel (-exp (-z) * (1 / z + 1 / z ^ 2)) z := fun z hz => by
    have h := hasDerivAt_id' z
    convert (h.neg.exp).div h hz.ne' using 1
    · funext x; simp [Tilt.kernel]
    · dsimp only [Pi.neg_apply]; field_simp [hz.ne']; ring
  have hkd2 : ∀ z : ℝ, 0 < z →
      HasDerivAt (fun u => -exp (-u) * (1 / u + 1 / u ^ 2))
        (exp (-z) * (1 / z + 2 / z ^ 2 + 2 / z ^ 3)) z := fun z hz => by
    have h := hasDerivAt_id' z
    have h1 := h.neg.exp.neg
    have h2 := ((hasDerivAt_const z (1 : ℝ)).div h hz.ne').add
      ((hasDerivAt_const z (1 : ℝ)).div (h.pow 2) (pow_ne_zero 2 hz.ne'))
    convert h1.mul h2 using 1
    dsimp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Pi.neg_apply]
    field_simp [hz.ne']; ring
  have hk'_mono : MonotoneOn (fun u => -exp (-u) * (1 / u + 1 / u ^ 2)) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu => (hkd2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hkd2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu0 : 0 < u := interior_subset hu
        rw [(hkd2 u hu0).deriv]; positivity)
  let k : ℝ → ℝ := fun t => Tilt.kernel (m - t) + Tilt.kernel (m + t) - 2 * Tilt.kernel m
  have hk_nn : ∀ t ∈ Set.Icc 0 h, 0 ≤ k t := fun t ht => by
    have hkd : ∀ u ∈ Set.Icc 0 h,
        HasDerivAt k ((-exp (-(m + u)) * (1 / (m + u) + 1 / (m + u) ^ 2)) -
          (-exp (-(m - u)) * (1 / (m - u) + 1 / (m - u) ^ 2))) u := fun u hu => by
      have hm1 : 0 < m - u := by linarith [hu.2, hhm]
      have hm2 : 0 < m + u := by linarith [hu.1, hm]
      have h1 := (hkd1 (m - u) hm1).comp u ((hasDerivAt_const u m).sub (hasDerivAt_id' u))
      have h2 := (hkd1 (m + u) hm2).comp u ((hasDerivAt_id' u).const_add m)
      convert (h1.add h2).sub_const (2 * Tilt.kernel m) using 1
      · funext x; simp [k]
      · ring
    have hk_mono : MonotoneOn k (Set.Icc 0 h) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
        (fun u hu => (hkd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hkd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hkd u hu').deriv]
          have hle := hk'_mono (by linarith [hu'.2, hhm] : 0 < m - u)
            (by linarith [hu'.1, hm] : 0 < m + u) (by linarith [hu'.1])
          linarith)
    have h0 : k 0 = 0 := by simp [k]; ring
    have := hk_mono ⟨le_rfl, hh0⟩ ht ht.1
    linarith
  let g : ℝ → ℝ := fun t => Tilt.tail (m - t) - Tilt.tail (m + t) - 2 * t * Tilt.kernel m
  have hgd : ∀ u ∈ Set.Icc 0 h, HasDerivAt g (k u) u := fun u hu => by
    have hm1 : 0 < m - u := by linarith [hu.2, hhm]
    have hm2 : 0 < m + u := by linarith [hu.1, hm]
    have h1 := (Tilt.tail_deriv hm1).comp u ((hasDerivAt_const u m).sub (hasDerivAt_id' u))
    have h2 := (Tilt.tail_deriv hm2).comp u ((hasDerivAt_id' u).const_add m)
    have h3 := ((hasDerivAt_id' u).const_mul 2).mul_const (Tilt.kernel m)
    convert (h1.sub h2).sub h3 using 1
    · funext x; simp [g]
    · dsimp only [k]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 h) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun u hu => (hgd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hgd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hgd u (interior_subset hu)).deriv]; exact hk_nn u (interior_subset hu))
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hg_mono ⟨le_rfl, hh0⟩ ⟨hh0, le_rfl⟩ hh0
  have ha_eq : m - h = a := by dsimp only [m, h]; ring
  have hb_eq : m + h = b := by dsimp only [m, h]; ring
  have h2h : 2 * h = b - a := by dsimp only [h]; ring
  dsimp only [g] at hge hg0
  rw [ha_eq, hb_eq, h2h] at hge
  linarith

/-- Zero-integral derivative proof of the alternating series lower bound for `Tilt.tail b` on `(0, 1]`. -/
lemma tail_unit_series_lower {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Tilt.tail 1 - log b +
      ∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ k * (1 - b ^ k) / ((k * k.factorial : ℕ) : ℝ) ≤
    Tilt.tail b := by
  let S : ℝ → ℝ := fun u =>
    Tilt.tail 1 - log u +
      ∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ k * (1 - u ^ k) / ((k * k.factorial : ℕ) : ℝ)
  let f : ℝ → ℝ := fun u => Tilt.tail u - S u
  have hfd : ∀ u ∈ Set.Ioc (0 : ℝ) 1, HasDerivAt f ((altExpSum 9 u - exp (-u)) / u) u := fun u hu => by
    have hterm : ∀ k ∈ Finset.Icc 1 9,
        HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * (1 - x ^ k) / ((k * k.factorial : ℕ) : ℝ))
          (-((-u) ^ k / (k.factorial : ℝ)) / u) u := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 := (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).pow k)).const_mul ((-1 : ℝ) ^ k)).div_const
        ((k * k.factorial : ℕ) : ℝ)
      convert h1 using 1
      have hpow : (-u) ^ k = (-1 : ℝ) ^ k * u ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
      have huk : u ^ k = u ^ (k - 1) * u := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow, huk]
      push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hu.1.ne', hk_ne, hkf_ne]
      ring
    have hSd : HasDerivAt S
        (-1 / u + ∑ k ∈ Finset.Icc 1 9, -((-u) ^ k / (k.factorial : ℝ)) / u) u := by
      have h1 := (hasDerivAt_const u (Tilt.tail 1)).sub ((hasDerivAt_id' u).log hu.1.ne')
      have h2 := HasDerivAt.sum hterm
      convert h1.add h2 using 1
      · funext x; simp [S]
      · ring
    have hd := (Tilt.tail_deriv hu.1).sub hSd
    convert hd using 1
    have hsum_eq : altExpSum 9 u = 1 + ∑ k ∈ Finset.Icc 1 9, (-u) ^ k / (k.factorial : ℝ) := by
      unfold altExpSum
      rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
      congr 1
    have hsum_neg : (∑ k ∈ Finset.Icc 1 9, -((-u) ^ k / (k.factorial : ℝ)) / u) =
        -(∑ k ∈ Finset.Icc 1 9, (-u) ^ k / (k.factorial : ℝ)) / u := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum_eq, Tilt.kernel, hsum_neg]
    field_simp [hu.1.ne']; ring
  have hanti : AntitoneOn f (Set.Ioc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun u hu => (hfd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hfd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' := interior_subset hu
        rw [(hfd u hu').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [(altExpSum_bounds 4 u hu'.1.le).1]) hu'.1.le)
  have hf1 : f 1 = 0 := by simp [f, S]
  have hge := hanti ⟨hb0, hb1⟩ ⟨zero_lt_one, le_rfl⟩ hb1
  dsimp only [f, S] at hge hf1
  linarith

end TailBounds

end EdgeCert
end Lieb
