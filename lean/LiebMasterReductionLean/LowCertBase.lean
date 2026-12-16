module

public import LiebMasterReductionLean.FixedLog
public import LiebMasterReductionLean.LowReturnBound
public import LiebMasterReductionLean.LowRowBound
public import LiebMasterReductionLean.LowTwoDelete
public import LiebMasterReductionLean.LowLogMatching

/-!
# Low-norm finite certificate engine (`Appendix B.2`)

Formalizes the integer certificate checker and its real-analytic soundness proofs for:
1. Time cells `[j/S, (j+1)/S]` via exact rational cross-multiplication and the elementary
   cubic upper bound `log(1 + u) ≤ u - u^2/2 + u^3/3`.
2. Energy-mesh upper table `Utab` (10×10 grid) and its bilinear interpolation `Ufn`,
   including antitonicity in both arguments.
3. 1D pre-verified tangent lines for `z ↦ log(1 + 2 k₀ z) / (2 z)` via `Fixed.log_correct`.
4. Zero-calculus tangent bound for `v ↦ 1 / ((1 + k v)^2 + c)`.
5. 3D `CoverTree` checker supporting constant leaves and 4-corner bilinear-tangent leaves,
   discharged strictly by `decide +kernel`.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real Set
open scoped ComplexOrder Classical

namespace Lieb
namespace Low
namespace Cert

open Fixed

abbrev U : ℤ := Fixed.unit

def K0_int : ℤ := 164 * U / 100
def KLOW_int : ℤ := 2059 * U / 1000
def M0_int : ℤ := 7 * U / 10
def Z0_int : ℤ := 4 * U / 10
def E0_int : ℤ := 49 * U / 100

def dn (a b : ℤ) : ℤ := (a * b) / U
def up (a b : ℤ) : ℤ := (a * b + U - 1) / U
def ceilDiv (a b : ℤ) : ℤ := (a + b - 1) / b

lemma val_U : val U = 1 := Fixed.val_unit
lemma val_K0 : val K0_int = 164 / 100 := by unfold val K0_int U Fixed.unit; norm_num
lemma val_KLOW : val KLOW_int = 2059 / 1000 := by unfold val KLOW_int U Fixed.unit; norm_num
lemma val_M0 : val M0_int = 7 / 10 := by unfold val M0_int U Fixed.unit; norm_num
lemma val_Z0 : val Z0_int = 4 / 10 := by unfold val Z0_int U Fixed.unit; norm_num
lemma val_E0 : val E0_int = 49 / 100 := by unfold val E0_int U Fixed.unit; norm_num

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

lemma val_add_eq (a b : ℤ) : val (a + b) = val a + val b := by
  unfold val; push_cast; ring

lemma val_sub_eq (a b : ℤ) : val (a - b) = val a - val b := by
  unfold val; push_cast; ring

lemma val_lt_of_int {a b : ℤ} (h : a < b) : val a < val b := by
  unfold val
  exact div_lt_div_of_pos_right (by exact_mod_cast h) Fixed.unit_pos

lemma val_min (a b : ℤ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Fixed.val_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Fixed.val_le.mpr h)]

/-! ### Part 1: Elementary calculus & algebraic bounds -/

/-- `log(1 + u) ≤ u - u^2 / 2 + u^3 / 3` for all `u ≥ 0`. -/
theorem log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f (t : ℝ) : ℝ := t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3)
        (1 - 2 * t ^ 1 / 2 + 3 * t ^ 2 / 3) t :=
      ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hl : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      simpa using hl.log h1t.ne'
    have h3 := h1.fun_sub h2
    have hval : 1 - 2 * t ^ 1 / 2 + 3 * t ^ 2 / 3 - 1 / (1 + t) = t ^ 3 / (1 + t) := by
      rw [eq_div_iff h1t.ne', sub_mul, div_mul_cancel₀ _ h1t.ne']; ring
    rw [hval] at h3
    exact h3
  have hcont : ContinuousOn f (Icc 0 u) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 u)) :=
    fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff fun t ht => by
    have htI := interior_subset ht
    rw [(hderiv t htI).deriv]
    exact div_nonneg (pow_nonneg htI.1 3) (by linarith [htI.1])
  have h0u := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0u hf0
  linarith

/-- `u - u^2 / 2 ≤ log(1 + u)` for all `u ≥ 0`. -/
theorem log_one_add_ge_quad {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f (t : ℝ) : ℝ := Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u, HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have hl : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      simpa using hl.log h1t.ne'
    have h2 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * t ^ 1 / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h4 := (h1.fun_sub h2).fun_add h3
    have hval : 1 / (1 + t) - 1 + 2 * t ^ 1 / 2 = t ^ 2 / (1 + t) := by
      rw [eq_div_iff h1t.ne', add_mul, sub_mul, div_mul_cancel₀ _ h1t.ne']; ring
    rw [hval] at h4
    exact h4
  have hcont : ContinuousOn f (Icc 0 u) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 u)) :=
    fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff fun t ht => by
    have htI := interior_subset ht
    rw [(hderiv t htI).deriv]
    exact div_nonneg (sq_nonneg t) (by linarith [htI.1])
  have h0u := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0u hf0
  linarith

/-- Convexity-based tangent lower bound for `u ↦ log(1 + u) / u` on `(0, 2 u₀]`. -/
theorem log_div_tangent {u₀ L u : ℝ} (hu₀ : 0 < u₀) (hL : L ≤ Real.log (1 + u₀))
    (hu_pos : 0 < u) (hu_le : u ≤ 2 * u₀) :
    (2 * u₀ - u) / u₀ ^ 2 * L + (u - u₀) / (u₀ * (1 + u₀)) ≤ Real.log (1 + u) / u := by
  -- Step 1: N(t) = 2*log(1+t) - 2*t/(1+t) - t^2/(1+t)^2 ≥ 0 for t ≥ 0
  have hN_nn : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 2 * Real.log (1 + t) - 2 * t / (1 + t) - t ^ 2 / (1 + t) ^ 2 := by
    intro t ht
    let N (x : ℝ) : ℝ := 2 * Real.log (1 + x) - 2 * x / (1 + x) - x ^ 2 / (1 + x) ^ 2
    have hderiv : ∀ x ∈ Icc (0 : ℝ) t, HasDerivAt N (2 * x ^ 2 / (1 + x) ^ 3) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have hl : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      have h1 : HasDerivAt (fun y : ℝ => 2 * Real.log (1 + y)) (2 * (1 / (1 + x))) x :=
        (hl.log h1x.ne').const_mul 2
      have h2 : HasDerivAt (fun y : ℝ => 2 * y / (1 + y))
          ((2 * 1 * (1 + x) - 2 * x * 1) / (1 + x) ^ 2) x :=
        ((hasDerivAt_id x).const_mul 2).fun_div hl h1x.ne'
      have hsq : HasDerivAt (fun y : ℝ => (1 + y) ^ 2) (2 * (1 + x) ^ 1 * 1) x :=
        (hasDerivAt_pow 2 (1 + x)).comp x hl
      have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / (1 + y) ^ 2)
          ((2 * x ^ 1 * (1 + x) ^ 2 - x ^ 2 * (2 * (1 + x) ^ 1 * 1)) / ((1 + x) ^ 2) ^ 2) x :=
        (hasDerivAt_pow 2 x).fun_div hsq (pow_ne_zero 2 h1x.ne')
      have htot := (h1.fun_sub h2).fun_sub h3
      have hval : 2 * (1 / (1 + x)) - (2 * 1 * (1 + x) - 2 * x * 1) / (1 + x) ^ 2 -
          (2 * x ^ 1 * (1 + x) ^ 2 - x ^ 2 * (2 * (1 + x) ^ 1 * 1)) / ((1 + x) ^ 2) ^ 2 =
          2 * x ^ 2 / (1 + x) ^ 3 := by
        field_simp [h1x.ne']; ring
      rw [hval] at htot
      exact htot
    have hcont : ContinuousOn N (Icc 0 t) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ N (interior (Icc 0 t)) :=
      fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff fun x hx => by
      have hxI := interior_subset hx
      rw [(hderiv x hxI).deriv]
      exact div_nonneg (by positivity) (pow_nonneg (by linarith [hxI.1]) 3)
    have h0t := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hN0 : N 0 = 0 := by simp [N]
    dsimp only [N] at h0t hN0; linarith
  -- Step 2: ψ(x) = (x/(1+x) - log(1+x))/x^2 is monotone on (0, ∞)
  let φ (x : ℝ) : ℝ := Real.log (1 + x) / x
  let ψ (x : ℝ) : ℝ := (x / (1 + x) - Real.log (1 + x)) / x ^ 2
  have hφ_deriv : ∀ x : ℝ, 0 < x → HasDerivAt φ (ψ x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hl : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have h := (hl.log h1x.ne').fun_div (hasDerivAt_id x) hx.ne'
    dsimp only [id] at h
    have hval : (1 / (1 + x) * x - Real.log (1 + x) * 1) / x ^ 2 = ψ x := by
      dsimp only [ψ]; field_simp [hx.ne', h1x.ne']
    rw [hval] at h; exact h
  have hψ_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt ψ ((2 * Real.log (1 + x) - 2 * x / (1 + x) - x ^ 2 / (1 + x) ^ 2) / x ^ 3) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hl : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have h1 : HasDerivAt (fun y : ℝ => y / (1 + y)) ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
      (hasDerivAt_id x).fun_div hl h1x.ne'
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := hl.log h1x.ne'
    have hnum := h1.fun_sub h2
    have h := hnum.fun_div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx.ne')
    have hval : (((1 * (1 + x) - x * 1) / (1 + x) ^ 2 - 1 / (1 + x)) * x ^ 2 -
        (x / (1 + x) - Real.log (1 + x)) * ((2 : ℕ) * x ^ (2 - 1))) / (x ^ 2) ^ 2 =
        (2 * Real.log (1 + x) - 2 * x / (1 + x) - x ^ 2 / (1 + x) ^ 2) / x ^ 3 := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hx.ne', h1x.ne']; ring
    rw [hval] at h; exact h
  have hψ_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → ψ a ≤ ψ b := by
    intro a b ha hab
    have hcont : ContinuousOn ψ (Icc a b) :=
      fun x hx => (hψ_deriv x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ ψ (interior (Icc a b)) :=
      fun x hx => (hψ_deriv x (ha.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun x hx => by
      have hx_pos : 0 < x := ha.trans_le (interior_subset hx).1
      rw [(hψ_deriv x hx_pos).deriv]
      exact div_nonneg (hN_nn x hx_pos.le) (pow_nonneg hx_pos.le 3)
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  -- Step 3: φ u ≥ φ u₀ + ψ u₀ * (u - u₀)
  have htan : φ u₀ + ψ u₀ * (u - u₀) ≤ φ u := by
    let g (x : ℝ) : ℝ := φ x - φ u₀ - ψ u₀ * (x - u₀)
    have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (ψ x - ψ u₀) x := by
      intro x hx
      have hlin : HasDerivAt (fun y : ℝ => ψ u₀ * (y - u₀)) (ψ u₀ * (1 - 0)) x :=
        ((hasDerivAt_id x).fun_sub (hasDerivAt_const x u₀)).const_mul (ψ u₀)
      have htot := ((hφ_deriv x hx).fun_sub (hasDerivAt_const x (φ u₀))).fun_sub hlin
      simpa using htot
    rcases le_total u₀ u with hle | hle
    · have hcont : ContinuousOn g (Icc u₀ u) :=
        fun x hx => (hg_deriv x (hu₀.trans_le hx.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (interior (Icc u₀ u)) :=
        fun x hx => (hg_deriv x (hu₀.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc u₀ u) hcont hdiff fun x hx => by
        have hxI := interior_subset hx
        rw [(hg_deriv x (hu₀.trans_le hxI.1)).deriv]
        exact sub_nonneg.mpr (hψ_mono hu₀ hxI.1)
      have h0 := hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      have hg0 : g u₀ = 0 := by simp [g]
      dsimp only [g] at h0 hg0; linarith
    · have hcont : ContinuousOn (fun x => -g x) (Icc u u₀) :=
        fun x hx => (hg_deriv x (hu_pos.trans_le hx.1)).fun_neg.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun x => -g x) (interior (Icc u u₀)) :=
        fun x hx => (hg_deriv x (hu_pos.trans_le (interior_subset hx).1)).fun_neg.differentiableAt.differentiableWithinAt
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc u u₀) hcont hdiff fun x hx => by
        have hxI := interior_subset hx
        rw [(hg_deriv x (hu_pos.trans_le hxI.1)).fun_neg.deriv]
        have := hψ_mono (hu_pos.trans_le hxI.1) hxI.2
        linarith
      have h0 := hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      have hg0 : g u₀ = 0 := by simp [g]
      dsimp only [g] at h0 hg0; linarith
  -- Step 4: rewrite tangent and substitute L ≤ log(1 + u₀)
  have h1u0 : 0 < 1 + u₀ := by linarith
  have hrew : φ u₀ + ψ u₀ * (u - u₀) =
      (2 * u₀ - u) / u₀ ^ 2 * Real.log (1 + u₀) + (u - u₀) / (u₀ * (1 + u₀)) := by
    dsimp only [φ, ψ]
    field_simp [hu₀.ne', h1u0.ne']; ring
  rw [hrew] at htan
  have hcoeff : 0 ≤ (2 * u₀ - u) / u₀ ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have hsub := mul_le_mul_of_nonneg_left hL hcoeff
  dsimp only [φ] at htan
  linarith

/-- Zero-calculus tangent lower bound for `w ↦ 1 / (w^2 + c)` for `w ≥ 1, w₀ ≥ 1, 0 ≤ c ≤ 3`. -/
theorem inv_sq_add_tangent {w w₀ c : ℝ} (hw : 1 ≤ w) (hw₀ : 1 ≤ w₀)
    (hc0 : 0 ≤ c) (hc3 : c ≤ 3) :
    1 / (w₀ ^ 2 + c) - 2 * w₀ * (w - w₀) / (w₀ ^ 2 + c) ^ 2 ≤ 1 / (w ^ 2 + c) := by
  have hd : 0 < w ^ 2 + c := by nlinarith
  have hd0 : 0 < w₀ ^ 2 + c := by nlinarith
  have hdiff : 1 / (w ^ 2 + c) - (1 / (w₀ ^ 2 + c) - 2 * w₀ * (w - w₀) / (w₀ ^ 2 + c) ^ 2) =
      (w - w₀) ^ 2 * (w₀ * (2 * w + w₀) - c) / ((w ^ 2 + c) * (w₀ ^ 2 + c) ^ 2) := by
    field_simp [hd.ne', hd0.ne']; ring
  have hfac : 0 ≤ w₀ * (2 * w + w₀) - c := by nlinarith
  have hnn : 0 ≤ (w - w₀) ^ 2 * (w₀ * (2 * w + w₀) - c) / ((w ^ 2 + c) * (w₀ ^ 2 + c) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hfac) (mul_pos hd (sq_pos_of_pos hd0)).le
  linarith

/-! ### Part 2: Integer TimeCell certificate -/

structure IntTimeCell where
  a_lo : ℤ
  c_lo : ℤ
  w_hi : ℤ
  r_lo : ℤ
  deriving Repr

def IntTimeCell.toReal (steps j : ℕ) (tc : IntTimeCell) : TimeCell :=
  { l := (j : ℝ) / steps
    h := ((j + 1 : ℕ) : ℝ) / steps
    a_lo := val tc.a_lo
    c_lo := val tc.c_lo
    w_hi := val tc.w_hi
    r_lo := val tc.r_lo }

def checkTimeCell (steps j : ℕ) (tc : IntTimeCell) : Bool :=
  let S : ℤ := steps
  let jz : ℤ := j
  let jp : ℤ := j + 1
  let P_den : ℤ := 100 * S * S
  let P_num : ℤ := P_den + 49 * jp * jp
  let D_den : ℤ := 2 * P_num
  let D_num : ℤ := D_den + 49 * jp * jp
  let A_num : ℤ := P_den * D_den
  let A_den : ℤ := P_num * (D_num + D_den)
  let B_num : ℤ := 5 * S * D_den
  let B_den : ℤ := 5 * S * D_num + 2 * jp * D_den
  let G_num : ℤ := A_num * B_den + B_num * A_den
  let G_den : ℤ := A_den * B_den
  let q : ℤ := 10 * S - 7 * jp
  decide (0 < S) && decide (j < steps) &&
  decide (0 ≤ tc.a_lo) && decide (0 ≤ tc.c_lo) &&
  decide (tc.a_lo * (S * (10 * S - 7 * jz) * G_den) ≤ U * (10 * jz * jz * G_num)) &&
  decide (tc.c_lo * (7 * S * (10 * S - 7 * jz)) ≤ U * 10 * (jz * (10 * S + 7 * jz))) &&
  decide (U * 10 * (5 * S * (6 * q * q - 21 * q + 98) - 3 * q * q * q) ≤ tc.w_hi * (21 * S * q * q * q)) &&
  decide (tc.r_lo * (4 * S ^ 4 * P_num ^ 3 * (D_num + D_den) * D_num ^ 2) ≤
    U * ((jp ^ 4 - jz ^ 4) * P_den ^ 3 * D_den ^ 3))

theorem checkTimeCell_sound {steps j : ℕ} {tc : IntTimeCell}
    (h : checkTimeCell steps j tc = true) :
    (tc.toReal steps j).Valid := by
  unfold checkTimeCell at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hS_pos, hj_lt⟩, ha_nn⟩, hc_nn⟩, ha_i⟩, hc_i⟩, hw_i⟩, hr_i⟩ := h
  set S : ℤ := (steps : ℤ)
  set jz : ℤ := (j : ℤ)
  set jp : ℤ := (j : ℤ) + 1
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS_pos
  have hjr0 : (0 : ℝ) ≤ jz := by dsimp only [jz]; exact_mod_cast (Int.natCast_nonneg j)
  have hj_lt_r : (jz : ℝ) < S := by dsimp only [jz, S]; exact_mod_cast hj_lt
  have hjp_le : (jp : ℝ) ≤ S := by
    have : jp ≤ S := by omega
    exact_mod_cast this
  have hjp_pos : (0 : ℝ) < jp := by positivity
  have hq_pos : (0 : ℝ) < 10 * (S : ℝ) - 7 * jp := by linarith
  have h10l_pos : (0 : ℝ) < 10 * (S : ℝ) - 7 * jz := by linarith
  -- Exact rational expressions for ellS, piS, dS, gS, sigmaS
  set P_den : ℤ := 100 * S * S
  set P_num : ℤ := P_den + 49 * jp * jp
  set D_den : ℤ := 2 * P_num
  set D_num : ℤ := D_den + 49 * jp * jp
  set A_num : ℤ := P_den * D_den
  set A_den : ℤ := P_num * (D_num + D_den)
  set B_num : ℤ := 5 * S * D_den
  set B_den : ℤ := 5 * S * D_num + 2 * jp * D_den
  set G_num : ℤ := A_num * B_den + B_num * A_den
  set G_den : ℤ := A_den * B_den
  have hPden_p : (0 : ℝ) < P_den := by positivity
  have hPnum_p : (0 : ℝ) < P_num := by positivity
  have hDden_p : (0 : ℝ) < D_den := by positivity
  have hDnum_p : (0 : ℝ) < D_num := by positivity
  have hAden_p : (0 : ℝ) < A_den := by positivity
  have hBden_p : (0 : ℝ) < B_den := by positivity
  have hGden_p : (0 : ℝ) < G_den := by positivity
  have h_l : (tc.toReal steps j).l = (jz : ℝ) / S := by simp [IntTimeCell.toReal, S, jz]
  have h_h : (tc.toReal steps j).h = (jp : ℝ) / S := by simp [IntTimeCell.toReal, S, jp]
  have h_pi : piS ((jp : ℝ) / S) = (P_num : ℝ) / P_den := by
    unfold piS ellS mu0
    push_cast [P_num, P_den]
    field_simp [hSr.ne']; ring
  have h_d : dS ((jp : ℝ) / S) = (D_num : ℝ) / D_den := by
    unfold dS; rw [h_pi]; unfold ellS mu0
    push_cast [D_num, D_den, P_num, P_den]
    field_simp [hSr.ne', hPnum_p.ne']; ring
  have h_g : gS ((jp : ℝ) / S) = (G_num : ℝ) / G_den := by
    unfold gS; rw [h_pi, h_d]; unfold z0
    have h1 : 1 / (((P_num : ℝ) / P_den) * (1 + (D_num : ℝ) / D_den)) = (A_num : ℝ) / A_den := by
      push_cast [A_num, A_den]
      field_simp [hPden_p.ne', hPnum_p.ne', hDden_p.ne', (show (D_num : ℝ) + D_den ≠ 0 by positivity)]; ring
    have h2 : 1 / ((D_num : ℝ) / D_den + (jp : ℝ) / S * (4 / 10)) = (B_num : ℝ) / B_den := by
      push_cast [B_num, B_den]
      have hb' : 5 * (S : ℝ) * D_num + 2 * jp * D_den ≠ 0 := by positivity
      field_simp [hDden_p.ne', hSr.ne', hb']; ring
    rw [h1, h2]
    push_cast [G_num, G_den]
    field_simp [hAden_p.ne', hBden_p.ne']
  have h_sig : sigmaS ((jp : ℝ) / S) / piS ((jp : ℝ) / S) ^ 2 =
      ((P_den : ℝ) ^ 3 * (D_den : ℝ) ^ 3) /
        ((P_num : ℝ) ^ 3 * ((D_num : ℝ) + D_den) * (D_num : ℝ) ^ 2) := by
    unfold sigmaS; rw [h_pi, h_d]
    have hdd : (D_num : ℝ) + D_den ≠ 0 := by positivity
    field_simp [hPden_p.ne', hPnum_p.ne', hDden_p.ne', hDnum_p.ne', hdd]; ring
  have hu_pos : (0 : ℝ) < U := Fixed.unit_pos
  unfold TimeCell.Valid
  rw [h_l, h_h]
  refine ⟨div_nonneg hjr0 hSr.le,
    div_lt_div_of_pos_right (by push_cast [jp, jz]; linarith) hSr,
    (div_le_one hSr).mpr hjp_le,
    by simp only [IntTimeCell.toReal]; exact Fixed.val_nonneg.mpr ha_nn, ?_,
    by simp only [IntTimeCell.toReal]; exact Fixed.val_nonneg.mpr hc_nn, ?_, ?_, ?_⟩
  · -- a_lo bound
    simp only [IntTimeCell.toReal]
    rw [h_g]
    have h1l : 1 - ellS ((jz : ℝ) / S) = (10 * (S : ℝ) - 7 * jz) / (10 * S) := by
      unfold ellS mu0; field_simp [hSr.ne']
    rw [h1l]
    have hrhs : ((jz : ℝ) / S) ^ 2 * ((G_num : ℝ) / G_den) / ((10 * S - 7 * jz) / (10 * S)) =
        (10 * (jz : ℝ) ^ 2 * G_num) / (S * (10 * S - 7 * jz) * G_den) := by
      field_simp [hSr.ne', hGden_p.ne', h10l_pos.ne']
    rw [hrhs, val, div_le_div_iff₀ hu_pos (by positivity)]
    have ha_r : (tc.a_lo : ℝ) * (S * (10 * S - 7 * jz) * G_den) ≤
        U * (10 * jz * jz * G_num) := by exact_mod_cast ha_i
    linarith [ha_r, show (10 * (jz : ℝ) ^ 2 * G_num) * U = U * (10 * jz * jz * G_num) by ring]
  · -- c_lo bound
    simp only [IntTimeCell.toReal]
    have hc_eq : cS ((jz : ℝ) / S) =
        (10 * (jz : ℝ) * (10 * S + 7 * jz)) / (7 * S * (10 * S - 7 * jz)) := by
      unfold cS ellS mu0; field_simp [hSr.ne', h10l_pos.ne']
    rw [hc_eq, val, div_le_div_iff₀ hu_pos (by positivity)]
    have hc_r : (tc.c_lo : ℝ) * (7 * S * (10 * S - 7 * jz)) ≤
        U * 10 * (jz * (10 * S + 7 * jz)) := by exact_mod_cast hc_i
    linarith [hc_r, show 10 * (jz : ℝ) * (10 * S + 7 * jz) * U = U * 10 * (jz * (10 * S + 7 * jz)) by ring]
  · -- w_hi bound via log_one_add_le_cubic!
    simp only [IntTimeCell.toReal]
    set q : ℤ := 10 * S - 7 * jp
    have hqr : (q : ℝ) = 10 * S - 7 * jp := by push_cast [q]; ring
    have hqr_pos : (0 : ℝ) < q := hqr ▸ hq_pos
    have hratio : (1 - ellS ((jz : ℝ) / S)) / (1 - ellS ((jp : ℝ) / S)) = 1 + 7 / (q : ℝ) := by
      unfold ellS mu0
      have h1 : 1 - (jp : ℝ) / S * (7 / 10) = (q : ℝ) / (10 * S) := by
        rw [hqr]; field_simp [hSr.ne']
      have h2 : 1 - (jz : ℝ) / S * (7 / 10) = ((q : ℝ) + 7) / (10 * S) := by
        rw [hqr]; push_cast [jp, jz]; field_simp [hSr.ne']; ring
      rw [h1, h2]; field_simp [hSr.ne', hqr_pos.ne']
    rw [hratio]
    have hlog := log_one_add_le_cubic (by positivity : (0 : ℝ) ≤ 7 / (q : ℝ))
    have hdiff_le : (Real.log (1 + 7 / (q : ℝ)) - mu0 * ((jp : ℝ) / S - (jz : ℝ) / S)) / mu0 ^ 2 ≤
        10 * (5 * (S : ℝ) * (6 * (q : ℝ) ^ 2 - 21 * q + 98) - 3 * q ^ 3) / (21 * S * q ^ 3) := by
      have hsub : Real.log (1 + 7 / (q : ℝ)) - mu0 * ((jp : ℝ) / S - (jz : ℝ) / S) ≤
          (7 / (q : ℝ) - (7 / (q : ℝ)) ^ 2 / 2 + (7 / (q : ℝ)) ^ 3 / 3) -
          mu0 * ((jp : ℝ) / S - (jz : ℝ) / S) := by linarith
      refine (div_le_div_of_nonneg_right hsub (sq_nonneg _)).trans_eq ?_
      unfold mu0
      have hjpz : (jp : ℝ) - jz = 1 := by push_cast [jp, jz]; ring
      have hsub2 : (jp : ℝ) / S - (jz : ℝ) / S = 1 / S := by rw [← sub_div, hjpz]
      rw [hsub2]
      field_simp [hSr.ne', hqr_pos.ne']; ring
    refine hdiff_le.trans ?_
    rw [val, div_le_div_iff₀ (by positivity) hu_pos]
    have hw_r : (U : ℝ) * 10 * (5 * S * (6 * q * q - 21 * q + 98) - 3 * q * q * q) ≤
        (tc.w_hi : ℝ) * (21 * S * q * q * q) := by exact_mod_cast hw_i
    linarith [hw_r,
      show 10 * (5 * (S : ℝ) * (6 * (q : ℝ) ^ 2 - 21 * q + 98) - 3 * q ^ 3) * U =
        U * 10 * (5 * S * (6 * q * q - 21 * q + 98) - 3 * q * q * q) by ring,
      show (tc.w_hi : ℝ) * (21 * S * q ^ 3) = tc.w_hi * (21 * S * q * q * q) by ring]
  · -- r_lo bound
    simp only [IntTimeCell.toReal]
    rw [h_sig]
    have hrhs : (((jp : ℝ) / S) ^ 4 - ((jz : ℝ) / S) ^ 4) / 4 *
        ((P_den : ℝ) ^ 3 * (D_den : ℝ) ^ 3 / ((P_num : ℝ) ^ 3 * ((D_num : ℝ) + D_den) * (D_num : ℝ) ^ 2)) =
        (((jp : ℝ) ^ 4 - (jz : ℝ) ^ 4) * P_den ^ 3 * D_den ^ 3) /
        (4 * S ^ 4 * P_num ^ 3 * (D_num + D_den) * D_num ^ 2) := by
      have hdd : (D_num : ℝ) + D_den ≠ 0 := by positivity
      field_simp [hSr.ne', hPnum_p.ne', hDnum_p.ne', hdd]
    rw [hrhs, val, div_le_div_iff₀ hu_pos (by positivity)]
    have hr_r : (tc.r_lo : ℝ) * (4 * S ^ 4 * P_num ^ 3 * (D_num + D_den) * D_num ^ 2) ≤
        U * ((jp ^ 4 - jz ^ 4) * P_den ^ 3 * D_den ^ 3) := by exact_mod_cast hr_i
    linarith [hr_r, show ((jp : ℝ) ^ 4 - jz ^ 4) * P_den ^ 3 * D_den ^ 3 * U =
      U * ((jp ^ 4 - jz ^ 4) * P_den ^ 3 * D_den ^ 3) by ring]

/-! ### Part 3: Energy mesh, Utab verifier, and bilinear Ufn -/

def meshInt (r : Fin 10) : ℤ :=
  match r.val with
  | 0 => 0
  | 1 => 25 * (U / 1000)
  | 2 => 60 * (U / 1000)
  | 3 => 105 * (U / 1000)
  | 4 => 160 * (U / 1000)
  | 5 => 220 * (U / 1000)
  | 6 => 285 * (U / 1000)
  | 7 => 350 * (U / 1000)
  | 8 => 420 * (U / 1000)
  | _ => 490 * (U / 1000)

def meshReal (r : Fin 10) : ℝ := val (meshInt r)

lemma meshReal_zero : meshReal 0 = 0 := by
  simp [meshReal, meshInt, val]

lemma meshReal_last : meshReal ⟨9, by omega⟩ = 49 / 100 := by
  unfold meshReal meshInt val U Fixed.unit; norm_num

lemma meshReal_inc (i : Fin 9) : meshReal i.castSucc < meshReal i.succ := by
  fin_cases i <;> (unfold meshReal meshInt val U Fixed.unit; norm_num)

lemma meshInt_inc (i : Fin 9) : meshInt i.castSucc < meshInt i.succ := by
  fin_cases i <;> decide

lemma meshInt_nonneg (r : Fin 10) : 0 ≤ meshInt r := by
  fin_cases r <;> decide

lemma meshReal_nonneg (r : Fin 10) : 0 ≤ meshReal r :=
  Fixed.val_nonneg.mpr (meshInt_nonneg r)

/-- Compute certified integer upper bound for cell `(r, s)` given time cell list and rebate lower bound. -/
def utabRowPart (cells : List IntTimeCell) (xr : ℤ) : List (ℤ × ℤ) × ℤ :=
  cells.foldl (fun (acc : List (ℤ × ℤ) × ℤ) (tc : IntTimeCell) =>
    let hh := U * U + tc.a_lo * xr
    let ff := hh + tc.c_lo * xr
    let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
    let b := ceilDiv (tc.w_hi * tc.c_lo * xr * U * U) (ff * ff)
    ((z, tc.a_lo) :: acc.1, acc.2 + b)) ([], 0)

def utabEntryUpper (part : List (ℤ × ℤ) × ℤ) (reb_lo ys : ℤ) : ℤ :=
  let s1 := part.1.foldl (fun acc (za : ℤ × ℤ) =>
    acc + ceilDiv (za.1 * U * U) (U * U + za.2 * ys)) 0
  s1 + part.2 - dn reb_lo ys

def checkUtabRow (cells : List IntTimeCell) (reb_lo : ℤ) (r : Fin 10)
    (row : Fin 10 → ℤ) : Bool :=
  let part := utabRowPart cells (meshInt r)
  (List.finRange 10).all fun s => decide (utabEntryUpper part reb_lo (meshInt s) ≤ row s)

def checkRebateSum (cells : List IntTimeCell) (reb_lo : ℤ) : Bool :=
  decide (reb_lo ≤ cells.foldl (fun acc tc => acc + tc.r_lo) 0)

def checkUtabMono (utab : Fin 10 → Fin 10 → ℤ) : Bool :=
  (List.finRange 9).all (fun i =>
    (List.finRange 10).all (fun j => decide (utab i.succ j ≤ utab i.castSucc j))) &&
  (List.finRange 10).all (fun i =>
    (List.finRange 9).all (fun j => decide (utab i j.succ ≤ utab i j.castSucc)))

private lemma foldl_add_eq {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma utabEntryUpper_eq (cells : List IntTimeCell) (reb_lo xr ys : ℤ) :
    utabEntryUpper (utabRowPart cells xr) reb_lo ys =
      (cells.map fun tc =>
        let hh := U * U + tc.a_lo * xr
        let ff := hh + tc.c_lo * xr
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * xr * U * U) (ff * ff)
        ceilDiv (z * U * U) (U * U + tc.a_lo * ys) + b).sum - dn reb_lo ys := by
  have hgen : ∀ (l : List IntTimeCell) (accL : List (ℤ × ℤ)) (accB : ℤ),
      let res := l.foldl (fun (acc : List (ℤ × ℤ) × ℤ) (tc : IntTimeCell) =>
        let hh := U * U + tc.a_lo * xr
        let ff := hh + tc.c_lo * xr
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * xr * U * U) (ff * ff)
        ((z, tc.a_lo) :: acc.1, acc.2 + b)) (accL, accB)
      (res.1.map fun za => ceilDiv (za.1 * U * U) (U * U + za.2 * ys)).sum + res.2 =
      (accL.map fun za => ceilDiv (za.1 * U * U) (U * U + za.2 * ys)).sum + accB +
      (l.map fun tc =>
        let hh := U * U + tc.a_lo * xr
        let ff := hh + tc.c_lo * xr
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * xr * U * U) (ff * ff)
        ceilDiv (z * U * U) (U * U + tc.a_lo * ys) + b).sum := by
    intro l
    induction l with
    | nil => intro accL accB; simp
    | cons a t ih =>
      intro accL accB
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp only [List.map_cons, List.sum_cons]
      ring
  unfold utabEntryUpper utabRowPart
  rw [foldl_add_eq, zero_add]
  have h := hgen cells [] 0
  simp only [List.map_nil, List.sum_nil, add_zero, zero_add] at h
  linarith

private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map f).sum = ∑ m : Fin l.length, f l[m.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun m : Fin (t.length + 1) => f (a :: t)[m.val])

theorem checkUtabRow_sound {M : ℕ} {cells : List IntTimeCell} (hlen : cells.length = M)
    (hvalid : ∀ m : Fin M, ((cells[m.val]'(by omega)).toReal M m.val).Valid)
    {reb_lo : ℤ} (hreb : checkRebateSum cells reb_lo = true)
    (r : Fin 10) {row : Fin 10 → ℤ} (hrow : checkUtabRow cells reb_lo r row = true) :
    ∀ s : Fin 10,
      (∑ m : Fin M,
        let tc := (cells[m.val]'(by omega)).toReal M m.val
        tc.w_hi * (optB tc.a_lo tc.c_lo (meshReal r) ^ 2 / (1 + tc.a_lo * meshReal s) +
          optSec tc.a_lo tc.c_lo (meshReal r))) -
      (∑ m : Fin M, ((cells[m.val]'(by omega)).toReal M m.val).r_lo) * meshReal s ≤
      val (row s) := by
  intro s
  have hreb_le : val reb_lo ≤ ∑ m : Fin M, ((cells[m.val]'(by omega)).toReal M m.val).r_lo := by
    unfold checkRebateSum at hreb
    simp only [decide_eq_true_eq] at hreb
    rw [foldl_add_eq, zero_add] at hreb
    have hsum_eq : ∑ m : Fin M, ((cells[m.val]'(by omega)).toReal M m.val).r_lo =
        val ((cells.map fun tc => tc.r_lo).sum) := by
      simp only [IntTimeCell.toReal, val]
      rw [← Finset.sum_div]
      congr 1
      have hlist : (cells.map fun tc => tc.r_lo).sum =
          ∑ m : Fin M, (cells[m.val]'(by omega)).r_lo := by
        subst hlen; exact list_map_sum_eq_fin_sum cells (fun tc => tc.r_lo)
      rw [hlist]; push_cast; rfl
    rw [hsum_eq]; exact Fixed.val_le.mpr hreb
  unfold checkUtabRow at hrow
  simp only [List.all_eq_true, decide_eq_true_eq] at hrow
  have hs_le : utabEntryUpper (utabRowPart cells (meshInt r)) reb_lo (meshInt s) ≤ row s :=
    hrow s (List.mem_finRange s)
  rw [utabEntryUpper_eq] at hs_le
  have hterm_le (m : Fin M) :
      let ic := cells[m.val]'(by omega)
      let tc := ic.toReal M m.val
      let hh := U * U + ic.a_lo * meshInt r
      let ff := hh + ic.c_lo * meshInt r
      let z := ceilDiv (ic.w_hi * hh * hh) (ff * ff)
      let b := ceilDiv (ic.w_hi * ic.c_lo * meshInt r * U * U) (ff * ff)
      tc.w_hi * (optB tc.a_lo tc.c_lo (meshReal r) ^ 2 / (1 + tc.a_lo * meshReal s) +
        optSec tc.a_lo tc.c_lo (meshReal r)) ≤
      val (ceilDiv (z * U * U) (U * U + ic.a_lo * meshInt s) + b) := by
    intro ic tc hh ff z b
    have hv := hvalid m
    have ha_nn : 0 ≤ tc.a_lo := hv.2.2.2.1
    have hc_nn : 0 ≤ tc.c_lo := hv.2.2.2.2.2.1
    have ha_i : 0 ≤ ic.a_lo := Fixed.val_nonneg.mp ha_nn
    have hc_i : 0 ≤ ic.c_lo := Fixed.val_nonneg.mp hc_nn
    have hxr_nn : 0 ≤ meshInt r := meshInt_nonneg r
    have hys_nn : 0 ≤ meshInt s := meshInt_nonneg s
    have hU_pos : (0 : ℤ) < U := Fixed.unit_z
    have hUr : (0 : ℝ) < U := Fixed.unit_pos
    have hhh_pos : 0 < hh := by nlinarith
    have hff_pos : 0 < ff := by nlinarith
    have hden_y_pos : 0 < U * U + ic.a_lo * meshInt s := by nlinarith
    have hff_r : (0 : ℝ) < ff := by exact_mod_cast hff_pos
    have hdy_r : (0 : ℝ) < U * U + ic.a_lo * meshInt s := by exact_mod_cast hden_y_pos
    have h1 : tc.w_hi * optB tc.a_lo tc.c_lo (meshReal r) ^ 2 ≤ val z := by
      have hcz := int_le_ceilDiv (ic.w_hi * hh * hh) (mul_pos hff_pos hff_pos)
      have hdiv := div_le_div_of_nonneg_right hcz hUr.le
      refine Eq.trans_le ?_ hdiv
      dsimp only [tc, IntTimeCell.toReal, optB, meshReal, val, hh, ff]
      push_cast
      have h1a : (1 : ℝ) + (ic.a_lo : ℝ) / U * (meshInt r / U) =
          ((U : ℝ) * U + ic.a_lo * meshInt r) / (U * U) := by field_simp [hUr.ne']
      have h1ac : (1 : ℝ) + ((ic.a_lo : ℝ) / U + ic.c_lo / U) * (meshInt r / U) =
          ((U : ℝ) * U + ic.a_lo * meshInt r + ic.c_lo * meshInt r) / (U * U) := by
        field_simp [hUr.ne']; ring
      rw [h1a, h1ac]
      have hff' : (U : ℝ) * U + ic.a_lo * meshInt r + ic.c_lo * meshInt r ≠ 0 := by
        exact_mod_cast hff_pos.ne'
      field_simp [hUr.ne', hff']
    have h2 : tc.w_hi * optSec tc.a_lo tc.c_lo (meshReal r) ≤ val b := by
      rw [optSec_eq ha_nn hc_nn (meshReal_nonneg r)]
      have hcb := int_le_ceilDiv (ic.w_hi * ic.c_lo * meshInt r * U * U) (mul_pos hff_pos hff_pos)
      have hdiv := div_le_div_of_nonneg_right hcb hUr.le
      refine Eq.trans_le ?_ hdiv
      dsimp only [tc, IntTimeCell.toReal, meshReal, val, hh, ff]
      push_cast
      have h1ac : (1 : ℝ) + ((ic.a_lo : ℝ) / U + ic.c_lo / U) * (meshInt r / U) =
          ((U : ℝ) * U + ic.a_lo * meshInt r + ic.c_lo * meshInt r) / (U * U) := by
        field_simp [hUr.ne']; ring
      rw [h1ac]
      have hff' : (U : ℝ) * U + ic.a_lo * meshInt r + ic.c_lo * meshInt r ≠ 0 := by
        exact_mod_cast hff_pos.ne'
      field_simp [hUr.ne', hff']
    have h3 : val z / (1 + tc.a_lo * meshReal s) ≤
        val (ceilDiv (z * U * U) (U * U + ic.a_lo * meshInt s)) := by
      have hcq := int_le_ceilDiv (z * U * U) hden_y_pos
      have hdiv := div_le_div_of_nonneg_right hcq hUr.le
      refine Eq.trans_le ?_ hdiv
      dsimp only [tc, IntTimeCell.toReal, meshReal, val]
      push_cast
      have h1y : (1 : ℝ) + (ic.a_lo : ℝ) / U * (meshInt s / U) =
          ((U : ℝ) * U + ic.a_lo * meshInt s) / (U * U) := by field_simp [hUr.ne']
      rw [h1y]
      have hdy' : (U : ℝ) * U + ic.a_lo * meshInt s ≠ 0 := by exact_mod_cast hden_y_pos.ne'
      field_simp [hUr.ne', hdy']
    have h1y_pos : 0 < 1 + tc.a_lo * meshReal s := by
      have := mul_nonneg ha_nn (meshReal_nonneg s); linarith
    have hpart1 : tc.w_hi * (optB tc.a_lo tc.c_lo (meshReal r) ^ 2 / (1 + tc.a_lo * meshReal s)) ≤
        val (ceilDiv (z * U * U) (U * U + ic.a_lo * meshInt s)) := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right h1 h1y_pos.le).trans h3
    rw [mul_add, val_add_eq]
    linarith
  have hsum_le :
      (∑ m : Fin M,
        let tc := (cells[m.val]'(by omega)).toReal M m.val
        tc.w_hi * (optB tc.a_lo tc.c_lo (meshReal r) ^ 2 / (1 + tc.a_lo * meshReal s) +
          optSec tc.a_lo tc.c_lo (meshReal r))) ≤
      val ((cells.map fun tc =>
        let hh := U * U + tc.a_lo * meshInt r
        let ff := hh + tc.c_lo * meshInt r
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * meshInt r * U * U) (ff * ff)
        ceilDiv (z * U * U) (U * U + tc.a_lo * meshInt s) + b).sum) := by
    have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hterm_le m
    refine h1.trans_eq ?_
    unfold val
    rw [← Finset.sum_div]
    congr 1
    have hlist : (cells.map fun tc =>
        let hh := U * U + tc.a_lo * meshInt r
        let ff := hh + tc.c_lo * meshInt r
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * meshInt r * U * U) (ff * ff)
        ceilDiv (z * U * U) (U * U + tc.a_lo * meshInt s) + b).sum =
      ∑ m : Fin M,
        let tc := cells[m.val]'(by omega)
        let hh := U * U + tc.a_lo * meshInt r
        let ff := hh + tc.c_lo * meshInt r
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * meshInt r * U * U) (ff * ff)
        ceilDiv (z * U * U) (U * U + tc.a_lo * meshInt s) + b := by
      subst hlen
      exact list_map_sum_eq_fin_sum cells _
    rw [hlist]; push_cast; rfl
  have hreb_term : val (dn reb_lo (meshInt s)) ≤
      (∑ m : Fin M, ((cells[m.val]'(by omega)).toReal M m.val).r_lo) * meshReal s := by
    exact (val_dn_le reb_lo (meshInt s)).trans
      (mul_le_mul_of_nonneg_right hreb_le (meshReal_nonneg s))
  have hrow_r : val ((cells.map fun tc =>
        let hh := U * U + tc.a_lo * meshInt r
        let ff := hh + tc.c_lo * meshInt r
        let z := ceilDiv (tc.w_hi * hh * hh) (ff * ff)
        let b := ceilDiv (tc.w_hi * tc.c_lo * meshInt r * U * U) (ff * ff)
        ceilDiv (z * U * U) (U * U + tc.a_lo * meshInt s) + b).sum) -
      val (dn reb_lo (meshInt s)) ≤ val (row s) := by
    rw [← val_sub_eq]; exact Fixed.val_le.mpr hs_le
  linarith

/-- Explicit cell index on the 10-point mesh for any `x : ℝ`. -/
def meshCell (x : ℝ) : Fin 9 :=
  if x < meshReal ⟨1, by decide⟩ then ⟨0, by decide⟩
  else if x < meshReal ⟨2, by decide⟩ then ⟨1, by decide⟩
  else if x < meshReal ⟨3, by decide⟩ then ⟨2, by decide⟩
  else if x < meshReal ⟨4, by decide⟩ then ⟨3, by decide⟩
  else if x < meshReal ⟨5, by decide⟩ then ⟨4, by decide⟩
  else if x < meshReal ⟨6, by decide⟩ then ⟨5, by decide⟩
  else if x < meshReal ⟨7, by decide⟩ then ⟨6, by decide⟩
  else if x < meshReal ⟨8, by decide⟩ then ⟨7, by decide⟩
  else ⟨8, by decide⟩

lemma meshReal_mono {p q : Fin 10} (hpq : p ≤ q) : meshReal p ≤ meshReal q := by
  have h : meshInt p ≤ meshInt q := by
    fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | decide
  exact Fixed.val_le.mpr h

lemma meshReal_lt_of_lt {p q : Fin 10} (hpq : p < q) : meshReal p < meshReal q := by
  have h : meshInt p < meshInt q := by
    fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | decide
  exact val_lt_of_int h

private lemma meshCell_spec (x : ℝ) :
    ((meshCell x).val = 0 ∨ meshReal (meshCell x).castSucc ≤ x) ∧
    ((meshCell x).val = 8 ∨ x < meshReal (meshCell x).succ) := by
  unfold meshCell
  split_ifs
  all_goals
    constructor <;> first | (left; rfl) | (right; simp only [Fin.castSucc_mk, Fin.succ_mk]; linarith)

private lemma meshCell_of_interval {a : Fin 9} {x : ℝ}
    (h1 : meshReal a.castSucc ≤ x) (h2 : x ≤ meshReal a.succ) :
    meshCell x = a ∨ (x = meshReal a.succ ∧ a.val < 8 ∧ (meshCell x).val = a.val + 1) := by
  set k := meshCell x
  have hk := meshCell_spec x
  rcases lt_trichotomy k.val a.val with hlt | heq | hgt
  · have hlt' : x < meshReal k.succ := hk.2.resolve_left (by omega)
    have hmo := meshReal_mono (show k.succ ≤ a.castSucc by simp [Fin.le_iff_val_le_val]; omega)
    linarith
  · left; exact Fin.ext heq
  · have hge : meshReal k.castSucc ≤ x := hk.1.resolve_left (by omega)
    have hmo := meshReal_mono (show a.succ ≤ k.castSucc by simp [Fin.le_iff_val_le_val]; omega)
    have hx_eq : x = meshReal a.succ := by linarith
    have hka : k.val = a.val + 1 := by
      by_contra hne
      have hlt2 : a.succ < k.castSucc := by simp [Fin.lt_def]; omega
      have := meshReal_lt_of_lt hlt2
      linarith
    right; exact ⟨hx_eq, by omega, hka⟩

private lemma meshCell_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 49 / 100) :
    meshReal (meshCell x).castSucc ≤ x ∧ x ≤ meshReal (meshCell x).succ := by
  have hk := meshCell_spec x
  constructor
  · rcases hk.1 with h0 | hle
    · have hcast : (meshCell x).castSucc = 0 := Fin.ext h0
      rw [hcast, meshReal_zero]; exact hx0
    · exact hle
  · rcases hk.2 with h8 | hlt
    · have hsuc : (meshCell x).succ = ⟨9, by decide⟩ := Fin.ext (by simp [h8])
      rw [hsuc, meshReal_last]; exact hx1
    · exact hlt.le

/-- Global continuous piecewise-bilinear upper bound `Ufn` from `Utab : Fin 10 → Fin 10 → ℝ`. -/
def UfnOf (Utab : Fin 10 → Fin 10 → ℝ) (E y : ℝ) : ℝ :=
  bilinEval meshReal Utab (meshCell E) (meshCell y) E y

/-- `bilinEval` agrees across any cell containing `(E, y)` (continuity across mesh lines). -/
theorem bilinEval_eq_UfnOf (Utab : Fin 10 → Fin 10 → ℝ)
    {i j : Fin 9} {E y : ℝ}
    (hEl : meshReal i.castSucc ≤ E) (hEr : E ≤ meshReal i.succ)
    (hyl : meshReal j.castSucc ≤ y) (hyr : y ≤ meshReal j.succ) :
    bilinEval meshReal Utab i j E y = UfnOf Utab E y := by
  have hstepE : ∀ (a : Fin 9), meshReal a.castSucc ≤ E → E ≤ meshReal a.succ →
      ∀ (y' : ℝ) (jj : Fin 9), bilinEval meshReal Utab a jj E y' =
        bilinEval meshReal Utab (meshCell E) jj E y' := by
    intro a h1 h2 y' jj
    rcases meshCell_of_interval h1 h2 with heq | ⟨hE_eq, _hlt, hidx⟩
    · rw [heq]
    · have hsucc_eq : (meshCell E).castSucc = a.succ := Fin.ext hidx
      generalize hk : meshCell E = k at hsucc_eq ⊢
      unfold bilinEval
      dsimp only
      rw [hE_eq]
      have h1a : (meshReal a.succ - meshReal a.castSucc) / (meshReal a.succ - meshReal a.castSucc) = 1 :=
        div_self (sub_ne_zero.mpr (meshReal_inc a).ne')
      rw [h1a, ← hsucc_eq, show meshReal k.castSucc - meshReal k.castSucc = 0 from sub_self _, zero_div]; ring
  have hstepY : ∀ (b : Fin 9), meshReal b.castSucc ≤ y → y ≤ meshReal b.succ →
      ∀ (E' : ℝ) (ii : Fin 9), bilinEval meshReal Utab ii b E' y =
        bilinEval meshReal Utab ii (meshCell y) E' y := by
    intro b h1 h2 E' ii
    rcases meshCell_of_interval h1 h2 with heq | ⟨hy_eq, _hlt, hidx⟩
    · rw [heq]
    · have hsucc_eq : (meshCell y).castSucc = b.succ := Fin.ext hidx
      generalize hk : meshCell y = k at hsucc_eq ⊢
      unfold bilinEval
      dsimp only
      rw [hy_eq]
      have h1b : (meshReal b.succ - meshReal b.castSucc) / (meshReal b.succ - meshReal b.castSucc) = 1 :=
        div_self (sub_ne_zero.mpr (meshReal_inc b).ne')
      rw [h1b, ← hsucc_eq, show meshReal k.castSucc - meshReal k.castSucc = 0 from sub_self _, zero_div]; ring
  unfold UfnOf
  rw [hstepE i hEl hEr y j, hstepY j hyl hyr E (meshCell E)]

/-- Antitonicity of `UfnOf` in both arguments on `[0, 0.49]` when `Utab` is nonincreasing. -/
theorem UfnOf_anti {Utab : Fin 10 → Fin 10 → ℝ}
    (h1 : ∀ (i : Fin 9) (j : Fin 10), Utab i.succ j ≤ Utab i.castSucc j)
    (h2 : ∀ (i : Fin 10) (j : Fin 9), Utab i j.succ ≤ Utab i j.castSucc)
    {E₁ E₂ y₁ y₂ : ℝ} (hE1 : 0 ≤ E₁) (hE12 : E₁ ≤ E₂) (hE2 : E₂ ≤ 49 / 100)
    (hy1 : 0 ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2 : y₂ ≤ 49 / 100) :
    UfnOf Utab E₂ y₂ ≤ UfnOf Utab E₁ y₁ := by
  have hcell_anti_E : ∀ (i j : Fin 9) {a b y : ℝ},
      meshReal i.castSucc ≤ a → a ≤ b → b ≤ meshReal i.succ →
      meshReal j.castSucc ≤ y → y ≤ meshReal j.succ →
      bilinEval meshReal Utab i j b y ≤ bilinEval meshReal Utab i j a y := by
    intro i j a b y ha hab hb hyl hyr
    unfold bilinEval
    have hdE : 0 < meshReal i.succ - meshReal i.castSucc := sub_pos.mpr (meshReal_inc i)
    have hdy : 0 < meshReal j.succ - meshReal j.castSucc := sub_pos.mpr (meshReal_inc j)
    set αa := (a - meshReal i.castSucc) / (meshReal i.succ - meshReal i.castSucc)
    set αb := (b - meshReal i.castSucc) / (meshReal i.succ - meshReal i.castSucc)
    set β := (y - meshReal j.castSucc) / (meshReal j.succ - meshReal j.castSucc)
    have hα : αa ≤ αb := div_le_div_of_nonneg_right (by linarith) hdE.le
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hdy.le
    have hβ1 : β ≤ 1 := (div_le_one hdy).mpr (by linarith)
    have hdiff : ((1 - β) * Utab i.succ j.castSucc + β * Utab i.succ j.succ) ≤
        ((1 - β) * Utab i.castSucc j.castSucc + β * Utab i.castSucc j.succ) := by
      nlinarith [h1 i j.castSucc, h1 i j.succ]
    nlinarith
  have hcell_anti_y : ∀ (i j : Fin 9) {E a b : ℝ},
      meshReal i.castSucc ≤ E → E ≤ meshReal i.succ →
      meshReal j.castSucc ≤ a → a ≤ b → b ≤ meshReal j.succ →
      bilinEval meshReal Utab i j E b ≤ bilinEval meshReal Utab i j E a := by
    intro i j E a b hEl hEr ha hab hb
    unfold bilinEval
    have hdE : 0 < meshReal i.succ - meshReal i.castSucc := sub_pos.mpr (meshReal_inc i)
    have hdy : 0 < meshReal j.succ - meshReal j.castSucc := sub_pos.mpr (meshReal_inc j)
    set α := (E - meshReal i.castSucc) / (meshReal i.succ - meshReal i.castSucc)
    set βa := (a - meshReal j.castSucc) / (meshReal j.succ - meshReal j.castSucc)
    set βb := (b - meshReal j.castSucc) / (meshReal j.succ - meshReal j.castSucc)
    have hβ : βa ≤ βb := div_le_div_of_nonneg_right (by linarith) hdy.le
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hdE.le
    have hα1 : α ≤ 1 := (div_le_one hdE).mpr (by linarith)
    have hle1 : Utab i.castSucc j.succ ≤ Utab i.castSucc j.castSucc := h2 i.castSucc j
    have hle2 : Utab i.succ j.succ ≤ Utab i.succ j.castSucc := h2 i.succ j
    have hline1 : (1 - βb) * Utab i.castSucc j.castSucc + βb * Utab i.castSucc j.succ ≤
        (1 - βa) * Utab i.castSucc j.castSucc + βa * Utab i.castSucc j.succ := by
      nlinarith only [hβ, hle1]
    have hline2 : (1 - βb) * Utab i.succ j.castSucc + βb * Utab i.succ j.succ ≤
        (1 - βa) * Utab i.succ j.castSucc + βa * Utab i.succ j.succ := by
      nlinarith only [hβ, hle2]
    nlinarith only [hα0, hα1, hline1, hline2]
  have hmid_cell_val : ∀ (a : Fin 9), a.val < 8 → (meshCell (meshReal a.succ)).val = a.val + 1 := by
    intro a ha8
    rcases meshCell_of_interval (meshReal_inc a).le le_rfl with heq | ⟨_, _, hidx⟩
    · exfalso
      have hk := (meshCell_spec (meshReal a.succ)).2
      rw [heq] at hk
      exact (hk.resolve_left (by omega)).false
    · exact hidx
  -- Antitonicity across cells in E for fixed y ∈ [0, 0.49]
  have hanti_E : ∀ {a b y : ℝ}, 0 ≤ a → a ≤ b → b ≤ 49 / 100 → 0 ≤ y → y ≤ 49 / 100 →
      UfnOf Utab b y ≤ UfnOf Utab a y := by
    intro a b y ha hab hb hy0 hy1
    have hcy := meshCell_bounds hy0 hy1
    suffices h : ∀ (d : ℕ) (a' b' : ℝ),
        0 ≤ a' → a' ≤ b' → b' ≤ 49 / 100 →
        (meshCell b').val - (meshCell a').val ≤ d →
        UfnOf Utab b' y ≤ UfnOf Utab a' y by
      exact h 9 a b ha hab hb (by omega)
    intro d
    induction d with
    | zero =>
      intro a' b' ha' hab' hb' hd
      have hca' := meshCell_bounds ha' (hab'.trans hb')
      have hcb' := meshCell_bounds (ha'.trans hab') hb'
      by_cases heq : meshCell a' = meshCell b'
      · unfold UfnOf; rw [← heq]
        exact hcell_anti_E (meshCell a') (meshCell y) hca'.1 hab' (heq ▸ hcb'.2) hcy.1 hcy.2
      · have hlt : (meshCell b').val < (meshCell a').val := by
          have hne : (meshCell a').val ≠ (meshCell b').val := fun e => heq (Fin.ext e)
          omega
        have hmono : meshReal (meshCell b').succ ≤ meshReal (meshCell a').castSucc :=
          meshReal_mono (by simp [Fin.le_iff_val_le_val]; omega)
        have haeq : a' = b' := by linarith [hca'.1, hcb'.2, hmono]
        rw [haeq]
    | succ d ih =>
      intro a' b' ha' hab' hb' hd
      by_cases hle : (meshCell b').val - (meshCell a').val ≤ d
      · exact ih a' b' ha' hab' hb' hle
      · have hca' := meshCell_bounds ha' (hab'.trans hb')
        have hcb' := meshCell_bounds (ha'.trans hab') hb'
        have hlt : (meshCell a').val < (meshCell b').val := by omega
        set mid := meshReal (meshCell a').succ
        have hmid_le_b : mid ≤ b' :=
          (meshReal_mono (by simp [Fin.le_iff_val_le_val]; omega)).trans hcb'.1
        have hmid_cell : (meshCell mid).val = (meshCell a').val + 1 :=
          hmid_cell_val (meshCell a') (by omega)
        have hstep1 : UfnOf Utab mid y ≤ UfnOf Utab a' y := by
          rw [← bilinEval_eq_UfnOf Utab (meshReal_inc (meshCell a')).le le_rfl hcy.1 hcy.2,
              ← bilinEval_eq_UfnOf Utab hca'.1 hca'.2 hcy.1 hcy.2]
          exact hcell_anti_E (meshCell a') (meshCell y) hca'.1 hca'.2 le_rfl hcy.1 hcy.2
        have hstep2 : UfnOf Utab b' y ≤ UfnOf Utab mid y :=
          ih mid b' (ha'.trans hca'.2) hmid_le_b hb' (by omega)
        exact hstep2.trans hstep1
  -- Antitonicity across cells in y for fixed E ∈ [0, 0.49]
  have hanti_y : ∀ {E a b : ℝ}, 0 ≤ E → E ≤ 49 / 100 → 0 ≤ a → a ≤ b → b ≤ 49 / 100 →
      UfnOf Utab E b ≤ UfnOf Utab E a := by
    intro E a b hE0 hE1 ha hab hb
    have hcE := meshCell_bounds hE0 hE1
    suffices h : ∀ (d : ℕ) (a' b' : ℝ),
        0 ≤ a' → a' ≤ b' → b' ≤ 49 / 100 →
        (meshCell b').val - (meshCell a').val ≤ d →
        UfnOf Utab E b' ≤ UfnOf Utab E a' by
      exact h 9 a b ha hab hb (by omega)
    intro d
    induction d with
    | zero =>
      intro a' b' ha' hab' hb' hd
      have hca' := meshCell_bounds ha' (hab'.trans hb')
      have hcb' := meshCell_bounds (ha'.trans hab') hb'
      by_cases heq : meshCell a' = meshCell b'
      · unfold UfnOf; rw [← heq]
        exact hcell_anti_y (meshCell E) (meshCell a') hcE.1 hcE.2 hca'.1 hab' (heq ▸ hcb'.2)
      · have hlt : (meshCell b').val < (meshCell a').val := by
          have hne : (meshCell a').val ≠ (meshCell b').val := fun e => heq (Fin.ext e)
          omega
        have hmono : meshReal (meshCell b').succ ≤ meshReal (meshCell a').castSucc :=
          meshReal_mono (by simp [Fin.le_iff_val_le_val]; omega)
        have haeq : a' = b' := by linarith [hca'.1, hcb'.2, hmono]
        rw [haeq]
    | succ d ih =>
      intro a' b' ha' hab' hb' hd
      by_cases hle : (meshCell b').val - (meshCell a').val ≤ d
      · exact ih a' b' ha' hab' hb' hle
      · have hca' := meshCell_bounds ha' (hab'.trans hb')
        have hcb' := meshCell_bounds (ha'.trans hab') hb'
        have hlt : (meshCell a').val < (meshCell b').val := by omega
        set mid := meshReal (meshCell a').succ
        have hmid_le_b : mid ≤ b' :=
          (meshReal_mono (by simp [Fin.le_iff_val_le_val]; omega)).trans hcb'.1
        have hmid_cell : (meshCell mid).val = (meshCell a').val + 1 :=
          hmid_cell_val (meshCell a') (by omega)
        have hstep1 : UfnOf Utab E mid ≤ UfnOf Utab E a' := by
          rw [← bilinEval_eq_UfnOf Utab hcE.1 hcE.2 (meshReal_inc (meshCell a')).le le_rfl,
              ← bilinEval_eq_UfnOf Utab hcE.1 hcE.2 hca'.1 hca'.2]
          exact hcell_anti_y (meshCell E) (meshCell a') hcE.1 hcE.2 hca'.1 hca'.2 le_rfl
        have hstep2 : UfnOf Utab E b' ≤ UfnOf Utab E mid :=
          ih mid b' (ha'.trans hca'.2) hmid_le_b hb' (by omega)
        exact hstep2.trans hstep1
  exact (hanti_y (hE1.trans hE12) hE2 hy1 hy12 hy2).trans (hanti_E hE1 hE12 hE2 hy1 (hy12.trans hy2))

/-! ### Part 4: 1D Tangent table for `log(1 + 2 k₀ z) / (2 z)` -/

structure IntTangent where
  z_max : ℤ
  u : ℤ
  hint : ℤ
  c0 : ℤ
  c1 : ℤ
  deriving Repr

def checkTangent (tg : IntTangent) : Bool :=
  if tg.u == 0 then
    decide (tg.c0 ≤ K0_int) && decide (K0_int * K0_int ≤ tg.c1 * U)
  else
    let L := Fixed.logLo tg.hint
    decide (0 < tg.u) && decide (0 < tg.z_max) && decide (0 ≤ tg.c1) &&
    Fixed.logCheck (U + tg.u) tg.hint &&
    decide (tg.z_max * K0_int ≤ tg.u * U) &&
    decide (tg.c0 * (tg.u * (U + tg.u)) ≤ K0_int * (2 * L * (U + tg.u) - tg.u * U)) &&
    decide (2 * K0_int * K0_int * (L * (U + tg.u) - tg.u * U) ≤ tg.c1 * (tg.u * tg.u * (U + tg.u)))

lemma checkTangent_c1_nonneg {tg : IntTangent} (h : checkTangent tg = true) :
    0 ≤ val tg.c1 := by
  unfold checkTangent at h
  by_cases hu0 : tg.u = 0
  · simp only [hu0, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have : 0 ≤ tg.c1 := by have := Fixed.unit_z; nlinarith [mul_self_nonneg K0_int, h.2]
    exact Fixed.val_nonneg.mpr this
  · have hne : (tg.u == 0) = false := beq_false_of_ne hu0
    simp only [hne, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Fixed.val_nonneg.mpr h.1.1.1.1.2

theorem checkTangent_sound {tg : IntTangent} (h : checkTangent tg = true)
    {z : ℝ} (hz_pos : 0 < z) (hz_le : tg.u = 0 ∨ z ≤ val tg.z_max) :
    val tg.c0 - val tg.c1 * z ≤
      Real.log (1 + 2 * (164 / 100) * z) / (2 * z) := by
  unfold checkTangent at h
  by_cases hu0 : tg.u = 0
  · simp only [hu0, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlog := log_one_add_ge_quad (u := 2 * (164 / 100) * z) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ 2 * z)
    have hlhs : (2 * (164 / 100) * z - (2 * (164 / 100) * z) ^ 2 / 2) / (2 * z) =
        164 / 100 - (164 / 100) ^ 2 * z := by field_simp [hz_pos.ne']
    rw [hlhs] at hdiv
    have hc0 : val tg.c0 ≤ 164 / 100 := (Fixed.val_le.mpr h.1).trans_eq val_K0
    have hc1 : (164 / 100) ^ 2 ≤ val tg.c1 := by
      rw [← val_K0]
      unfold val
      have hUr : (0 : ℝ) < U := Fixed.unit_pos
      have h' : (K0_int : ℝ) * K0_int ≤ tg.c1 * U := by exact_mod_cast h.2
      rw [div_pow, div_le_div_iff₀ (pow_pos hUr 2) hUr]; nlinarith
    nlinarith
  · have hne : (tg.u == 0) = false := beq_false_of_ne hu0
    simp only [hne, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hu_pos, hzmax_pos⟩, _hc1_nn⟩, hlc⟩, hzmax_bd⟩, hc0_bd⟩, hc1_bd⟩ := h
    have hz_le' : z ≤ val tg.z_max := hz_le.resolve_left hu0
    have hUr : (0 : ℝ) < U := Fixed.unit_pos
    have hu_r : 0 < val tg.u := Fixed.val_pos.mpr hu_pos
    have hlog := (Fixed.log_correct hlc).1
    have h1u : val (U + tg.u) = 1 + val tg.u := by rw [val_add_eq, val_U]
    rw [h1u] at hlog
    have hu_le : 2 * (164 / 100) * z ≤ 2 * val tg.u := by
      have hz_u : val tg.z_max * val K0_int ≤ val tg.u := by
        unfold val
        have h' : (tg.z_max : ℝ) * K0_int ≤ tg.u * U := by exact_mod_cast hzmax_bd
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hUr hUr) hUr]
        nlinarith
      rw [val_K0] at hz_u
      nlinarith
    have htan := log_div_tangent hu_r hlog (by positivity : 0 < 2 * (164 / 100) * z) hu_le
    have hmul := mul_le_mul_of_nonneg_left htan (by norm_num : (0 : ℝ) ≤ 164 / 100)
    have htarget : 164 / 100 * (Real.log (1 + 2 * (164 / 100) * z) / (2 * (164 / 100) * z)) =
        Real.log (1 + 2 * (164 / 100) * z) / (2 * z) := by
      field_simp [hz_pos.ne']
    rw [htarget] at hmul
    set L := Fixed.logLo tg.hint
    have h1u_p : (0 : ℝ) < 1 + val tg.u := by linarith
    have hlin_eq : 164 / 100 * ((2 * val tg.u - 2 * (164 / 100) * z) / val tg.u ^ 2 * val L +
          (2 * (164 / 100) * z - val tg.u) / (val tg.u * (1 + val tg.u))) =
        (164 / 100) * (2 * val L / val tg.u - 1 / (1 + val tg.u)) -
        (2 * (164 / 100) ^ 2 * (val L / val tg.u ^ 2 - 1 / (val tg.u * (1 + val tg.u)))) * z := by
      field_simp [hu_r.ne', h1u_p.ne']; ring
    rw [hlin_eq] at hmul
    have hUu_p : (0 : ℝ) < (U : ℝ) + tg.u := by
      have : (0 : ℤ) < U + tg.u := by unfold U; have := Fixed.unit_z; omega
      exact_mod_cast this
    have hu_int_p : (0 : ℝ) < tg.u := by exact_mod_cast hu_pos
    have hc0_le : val tg.c0 ≤ (164 / 100) * (2 * val L / val tg.u - 1 / (1 + val tg.u)) := by
      rw [← val_K0]
      have hrhs : val K0_int * (2 * val L / val tg.u - 1 / (1 + val tg.u)) =
          (K0_int : ℝ) * (2 * L * (U + tg.u) - tg.u * U) / (U * (tg.u * (U + tg.u))) := by
        unfold val; field_simp [hUr.ne', hu_int_p.ne', hUu_p.ne']
      rw [hrhs, val, div_le_div_iff₀ hUr (by positivity)]
      have h' : (tg.c0 : ℝ) * (tg.u * (U + tg.u)) ≤ K0_int * (2 * L * (U + tg.u) - tg.u * U) := by
        exact_mod_cast hc0_bd
      nlinarith
    have hc1_ge : 2 * (164 / 100) ^ 2 * (val L / val tg.u ^ 2 - 1 / (val tg.u * (1 + val tg.u))) ≤
        val tg.c1 := by
      rw [← val_K0]
      have hlhs : 2 * val K0_int ^ 2 * (val L / val tg.u ^ 2 - 1 / (val tg.u * (1 + val tg.u))) =
          2 * (K0_int : ℝ) * K0_int * (L * (U + tg.u) - tg.u * U) / (U * (tg.u * tg.u * (U + tg.u))) := by
        unfold val; field_simp [hUr.ne', hu_int_p.ne', hUu_p.ne']
      rw [hlhs, val, div_le_div_iff₀ (by positivity) hUr]
      have h' : 2 * (K0_int : ℝ) * K0_int * (L * (U + tg.u) - tg.u * U) ≤
          tg.c1 * (tg.u * tg.u * (U + tg.u)) := by exact_mod_cast hc1_bd
      nlinarith
    nlinarith

/-! ### Part 5: Row parameters & 3D CoverTree checker -/

/-- Exact integer row parameters `(8*h, 4*(a+2*d)*h^2, lam)` scaled by `U = 10^12`, matching `LowRowBound.rowList`. -/
def rowPar (idx : Fin 11) : ℤ × ℤ × ℤ :=
  match idx.val with
  | 0  => (8 * 173 * (U / 1000), 4 * (875 + 2 * 48) * 173 * 173 * (U / 1000000000), 0)
  | 1  => (8 * 180 * (U / 1000), 4 * (875 + 2 * 48) * 180 * 180 * (U / 1000000000), 10 * (U / 10000))
  | 2  => (8 * 190 * (U / 1000), 4 * (874 + 2 * 48) * 190 * 190 * (U / 1000000000), 60 * (U / 10000))
  | 3  => (8 * 200 * (U / 1000), 4 * (872 + 2 * 48) * 200 * 200 * (U / 1000000000), 151 * (U / 10000))
  | 4  => (8 * 215 * (U / 1000), 4 * (867 + 2 * 44) * 215 * 215 * (U / 1000000000), 330 * (U / 10000))
  | 5  => (8 * 230 * (U / 1000), 4 * (866 + 2 * 36) * 230 * 230 * (U / 1000000000), 560 * (U / 10000))
  | 6  => (8 * 246 * (U / 1000), 4 * (840 + 2 * 34) * 246 * 246 * (U / 1000000000), 850 * (U / 10000))
  | 7  => (8 * 270 * (U / 1000), 4 * (825 + 2 * 29) * 270 * 270 * (U / 1000000000), 1310 * (U / 10000))
  | 8  => (8 * 290 * (U / 1000), 4 * (825 + 2 * 24) * 290 * 290 * (U / 1000000000), 1700 * (U / 10000))
  | 9  => (8 * 320 * (U / 1000), 4 * (825 + 2 * 20) * 320 * 320 * (U / 1000000000), 2250 * (U / 10000))
  | _  => (8 * 340 * (U / 1000), 4 * (825 + 2 * 20) * 340 * 340 * (U / 1000000000), 2650 * (U / 10000))

lemma rowPar_eq (idx : Fin 11) :
    let r := rowList idx
    let p := rowPar idx
    val p.1 = 8 * r.h ∧ val p.2.1 = 4 * (r.a + 2 * r.d) * r.h ^ 2 ∧ val p.2.2 = r.lam := by
  fin_cases idx <;>
    (dsimp only [rowList, rowPar]; unfold val U Fixed.unit; constructor <;> [norm_num; constructor <;> norm_num])

/-- The 3D edge-energy domain from Section 4.4 / `(aA.5)`. -/
def EdgeDomain (t' x' y' B' : ℝ) : Prop :=
  0 < t' ∧ t' < 4 / 10 ∧ 0 ≤ x' ∧ x' ≤ y' ∧
  x' + t' ^ 2 ≤ 49 / 100 ∧ y' + t' ^ 2 ≤ 49 / 100 ∧
  let H := (7 / 10 : ℝ) * (7 / 10 - t')
  let A := min H ((x' + y') / (2 * (1 - 7 / 10)))
  B' < t' ^ 2 + H ^ 2 + 2 * (A + t' * (H - A))

/-- Pointwise strict edge advantage needed by `(aA.7)` + `(aA.8)` + `(aA.10)`. -/
def EdgeWin (Ufn : ℝ → ℝ → ℝ) (t' x' y' B' : ℝ) : Prop :=
  ∃ k : ℝ, 164 / 100 ≤ k ∧
    ((t' ≤ 17 / 100 ∧ k ≤ 2059 / 1000) ∨
     (∃ idx : Fin 11,
       let r := rowList idx
       2 * k * t' ^ 2 ≤ 8 * r.h * t' - 4 * (r.a + 2 * r.d) * r.h ^ 2 - r.lam * B')) ∧
    Ufn (x' + t' ^ 2) y' + Ufn (y' + t' ^ 2) x' <
      Real.log (1 + 2 * (164 / 100) * (x' + y' + t' ^ 2)) / (2 * (x' + y' + t' ^ 2)) +
      (k - 164 / 100) / ((1 + k * (x' + y')) ^ 2 + 2 * k * t' ^ 2)

structure Box where
  t : ℤ
  T : ℤ
  x : ℤ
  X : ℤ
  y : ℤ
  Y : ℤ
  deriving Repr

def Box.In (b : Box) (t' x' y' : ℝ) : Prop :=
  val b.t ≤ t' ∧ t' ≤ val b.T ∧ val b.x ≤ x' ∧ x' ≤ val b.X ∧ val b.y ≤ y' ∧ y' ≤ val b.Y

def Box.Covered (Ufn : ℝ → ℝ → ℝ) (b : Box) : Prop :=
  ∀ t' x' y' B', EdgeDomain t' x' y' B' → b.In t' x' y' → EdgeWin Ufn t' x' y' B'

/-- Integer bilinear upper evaluation of `utab` at `(E, y)` inside mesh cell `(i, j)`. -/
def uCellHi (utab : Fin 10 → Fin 10 → ℤ) (i j : Fin 9) (E y : ℤ) : ℤ :=
  let a := meshInt i.castSucc
  let b := meshInt i.succ
  let c := meshInt j.castSucc
  let d := meshInt j.succ
  let f := (b - E) * ((d - y) * utab i.castSucc j.castSucc + (y - c) * utab i.castSucc j.succ)
  let g := (E - a) * ((d - y) * utab i.succ j.castSucc + (y - c) * utab i.succ j.succ)
  ceilDiv (f + g) ((b - a) * (d - c))

lemma bilinEval_le_uCellHi (utab : Fin 10 → Fin 10 → ℤ) (i j : Fin 9) (E y : ℤ) :
    bilinEval meshReal (fun r s => val (utab r s)) i j (val E) (val y) ≤
      val (uCellHi utab i j E y) := by
  have hab_i : 0 < meshInt i.succ - meshInt i.castSucc := sub_pos.mpr (meshInt_inc i)
  have hcd_i : 0 < meshInt j.succ - meshInt j.castSucc := sub_pos.mpr (meshInt_inc j)
  have hden_i : 0 < (meshInt i.succ - meshInt i.castSucc) * (meshInt j.succ - meshInt j.castSucc) :=
    mul_pos hab_i hcd_i
  have hUr : (0 : ℝ) < U := Fixed.unit_pos
  have hc := int_le_ceilDiv
    ((meshInt i.succ - E) * ((meshInt j.succ - y) * utab i.castSucc j.castSucc +
      (y - meshInt j.castSucc) * utab i.castSucc j.succ) +
     (E - meshInt i.castSucc) * ((meshInt j.succ - y) * utab i.succ j.castSucc +
      (y - meshInt j.castSucc) * utab i.succ j.succ)) hden_i
  have hdiv := div_le_div_of_nonneg_right hc hUr.le
  refine Eq.trans_le ?_ hdiv
  unfold bilinEval meshReal val
  have hab_r : (meshInt i.succ : ℝ) - meshInt i.castSucc ≠ 0 := by exact_mod_cast hab_i.ne'
  have hcd_r : (meshInt j.succ : ℝ) - meshInt j.castSucc ≠ 0 := by exact_mod_cast hcd_i.ne'
  push_cast
  field_simp [hUr.ne', hab_r, hcd_r]; ring

/-- Compute certified integer `k` for box `(t, T, X, Y)` and row index `rIdx` (`none` = small-`t`). -/
def certK (t T X Y : ℤ) (rIdx : Option (Fin 11)) : ℤ :=
  let P := up T T
  let p_hi := up t t
  let V := X + Y
  let H := up M0_int (M0_int - t)
  let A := min H (ceilDiv (V * U) (2 * (U - M0_int)))
  let B := P + up H H + 2 * (A + up T (H - A))
  match rIdx with
  | none => if T ≤ 17 * (U / 100) then KLOW_int else 0
  | some idx =>
    if t ≤ 0 then 0
    else
      let par := rowPar idx
      let z := par.2.1 + up par.2.2 B
      let n1 := dn par.1 t - z
      let n2 := dn par.1 T - z
      if n1 ≤ 0 ∨ n2 ≤ 0 then 0
      else min ((n1 * U) / (2 * p_hi)) ((n2 * U) / (2 * P))

lemma certK_valid {t T X Y : ℤ} {rIdx : Option (Fin 11)}
    (ht0 : 0 ≤ t) (hT_le : T ≤ Z0_int) (hk_pos : 0 < certK t T X Y rIdx)
    {t' x' y' B' : ℝ} (hdom : EdgeDomain t' x' y' B')
    (htl : val t ≤ t') (htr : t' ≤ val T) (hXr : x' ≤ val X) (hYr : y' ≤ val Y) :
    (t' ≤ 17 / 100 ∧ val (certK t T X Y rIdx) ≤ 2059 / 1000) ∨
    (∃ idx : Fin 11,
      let r := rowList idx
      2 * val (certK t T X Y rIdx) * t' ^ 2 ≤
        8 * r.h * t' - 4 * (r.a + 2 * r.d) * r.h ^ 2 - r.lam * B') := by
  rcases rIdx with _ | idx
  · left
    dsimp only [certK] at hk_pos ⊢
    split_ifs at hk_pos ⊢ with hT17
    · refine ⟨htr.trans ?_, val_KLOW.le⟩
      have h17 : val (17 * (U / 100)) = 17 / 100 := by unfold val U Fixed.unit; norm_num
      exact (Fixed.val_le.mpr hT17).trans_eq h17
    · omega
  · right
    refine ⟨idx, ?_⟩
    dsimp only [certK] at hk_pos ⊢
    split_ifs at hk_pos ⊢ with ht_le hnum
    · omega
    · omega
    push Not at ht_le hnum
    set P := up T T
    set p_hi := up t t
    set V := X + Y
    set H := up M0_int (M0_int - t)
    set A := min H (ceilDiv (V * U) (2 * (U - M0_int)))
    set B := P + up H H + 2 * (A + up T (H - A))
    set par := rowPar idx
    set z := par.2.1 + up par.2.2 B
    set n1 := dn par.1 t - z
    set n2 := dn par.1 T - z
    set k := min ((n1 * U) / (2 * p_hi)) ((n2 * U) / (2 * P))
    have hUr : (0 : ℝ) < U := Fixed.unit_pos
    have hT_pos : 0 < T := by
      have : val t < val T ∨ val t = val T := lt_or_eq_of_le (htl.trans htr)
      have : t ≤ T := Fixed.val_le.mp (htl.trans htr)
      omega
    have hp_hi_pos : 0 < p_hi := by
      have h0 : (0 : ℝ) < val t * val t := mul_pos (Fixed.val_pos.mpr ht_le) (Fixed.val_pos.mpr ht_le)
      exact Fixed.val_pos.mp (h0.trans_le (le_val_up t t))
    have hP_pos : 0 < P := by
      have h0 : (0 : ℝ) < val T * val T := mul_pos (Fixed.val_pos.mpr hT_pos) (Fixed.val_pos.mpr hT_pos)
      exact Fixed.val_pos.mp (h0.trans_le (le_val_up T T))
    -- Prove B' ≤ val B
    have hB_le : B' ≤ val B := by
      have hB_dom := hdom.2.2.2.2.2.2
      dsimp only at hB_dom
      set H' := (7 / 10 : ℝ) * (7 / 10 - t')
      set A' := min H' ((x' + y') / (2 * (1 - 7 / 10)))
      have hH_le : H' ≤ val H := by
        have h1 : H' ≤ val M0_int * val (M0_int - t) := by
          rw [val_sub_eq, val_M0]; dsimp only [H']; linarith
        exact h1.trans (le_val_up M0_int (M0_int - t))
      have hH'_nn : 0 ≤ H' := by dsimp only [H']; linarith [hdom.2.1]
      have hA_le : A' ≤ val A := by
        have hmin : val A = min (val H) (val (ceilDiv (V * U) (2 * (U - M0_int)))) := val_min _ _
        rw [hmin]
        refine min_le_min hH_le ?_
        have h2u : (0 : ℤ) < 2 * (U - M0_int) := by unfold M0_int U Fixed.unit; decide
        have hc := int_le_ceilDiv (V * U) h2u
        have hdiv := div_le_div_of_nonneg_right hc hUr.le
        have hv_le : (x' + y') / (2 * (1 - 7 / 10)) ≤ ((V * U : ℤ) : ℝ) / (2 * (U - M0_int) : ℤ) / U := by
          have hxv : x' + y' ≤ val V := by dsimp only [V]; rw [val_add_eq]; linarith
          have heq : ((V * U : ℤ) : ℝ) / (2 * (U - M0_int) : ℤ) / U = val V / (2 * (1 - 7 / 10)) := by
            have hUM : (U : ℝ) - M0_int = (U : ℝ) * (1 - 7 / 10) := by
              unfold M0_int U Fixed.unit; norm_num
            push_cast [val]; rw [hUM]; field_simp [hUr.ne']
          rw [heq]; exact div_le_div_of_nonneg_right hxv (by norm_num)
        exact hv_le.trans hdiv
      have hT_le1 : val T ≤ 1 := (Fixed.val_le.mpr hT_le).trans (by rw [val_Z0]; norm_num)
      have hA_le_H : A' ≤ H' := min_le_left _ _
      have hA_le_Hhi : val A ≤ val H := Fixed.val_le.mpr (min_le_left _ _)
      have hlin : A' + t' * (H' - A') ≤ val A + val T * (val H - val A) := by
        have h1 : A' + t' * (H' - A') ≤ A' + val T * (H' - A') := by nlinarith
        have h2 : A' + val T * (H' - A') = (1 - val T) * A' + val T * H' := by ring
        have h3 : (1 - val T) * A' + val T * H' ≤ (1 - val T) * val A + val T * val H := by
          have hT0 : 0 ≤ val T := (Fixed.val_nonneg.mpr ht0).trans (htl.trans htr)
          nlinarith
        linarith
      have hsq : t' ^ 2 ≤ val P := by
        have h1 : t' ^ 2 ≤ val T * val T := by nlinarith [hdom.1]
        exact h1.trans (le_val_up T T)
      have hHsq : H' ^ 2 ≤ val (up H H) := by
        have h1 : H' ^ 2 ≤ val H * val H := by nlinarith
        exact h1.trans (le_val_up H H)
      have hTmul : val T * (val H - val A) ≤ val (up T (H - A)) := by
        rw [← val_sub_eq]; exact le_val_up T (H - A)
      have hB_eq : val B = val P + val (up H H) + 2 * (val A + val (up T (H - A))) := by
        dsimp only [B]; simp only [val_add_eq]; unfold val; push_cast; ring
      linarith
    -- Prove endpoint quadratic inequalities q(val t) ≤ 0 and q(val T) ≤ 0
    obtain ⟨hp1, hp2, hp3⟩ := rowPar_eq idx
    have hlam_nn : 0 ≤ (rowList idx).lam := by
      fin_cases idx <;> (dsimp only [rowList]; norm_num)
    have hz_ge : 4 * ((rowList idx).a + 2 * (rowList idx).d) * (rowList idx).h ^ 2 +
        (rowList idx).lam * B' ≤ val z := by
      dsimp only [z]; rw [val_add_eq, hp2, ← hp3]
      have h1 : val par.2.2 * B' ≤ val par.2.2 * val B :=
        mul_le_mul_of_nonneg_left hB_le (hp3.symm ▸ hlam_nn)
      linarith [le_val_up par.2.2 B]
    have hq_t : 2 * val k * val t ^ 2 ≤ 8 * (rowList idx).h * val t - val z := by
      have hk1 : k ≤ (n1 * U) / (2 * p_hi) := min_le_left _ _
      have h1 : (k : ℝ) ≤ ((n1 * U : ℤ) : ℝ) / (2 * p_hi : ℤ) :=
        (by exact_mod_cast hk1 : (k : ℝ) ≤ (((n1 * U) / (2 * p_hi) : ℤ) : ℝ)).trans
          (int_floor_div_le (n1 * U) (by omega))
      have h2 : 2 * val k * val p_hi ≤ val n1 := by
        have h2p : (0 : ℝ) < 2 * p_hi := by exact_mod_cast (show 0 < 2 * p_hi by omega)
        push_cast at h1
        have hm := (le_div_iff₀ h2p).mp h1
        unfold val
        have : 2 * ((k : ℝ) / U) * (p_hi / U) = (k : ℝ) * (2 * p_hi) / (U * U) := by ring
        rw [this, div_le_div_iff₀ (mul_pos hUr hUr) hUr]; nlinarith
      have htsq : val t ^ 2 ≤ val p_hi := by rw [sq]; exact le_val_up t t
      have hk_nn : 0 ≤ val k := Fixed.val_nonneg.mpr hk_pos.le
      have hn1_le : val n1 ≤ 8 * (rowList idx).h * val t - val z := by
        dsimp only [n1]; rw [val_sub_eq, ← hp1]; linarith [val_dn_le par.1 t]
      nlinarith
    have hq_T : 2 * val k * val T ^ 2 ≤ 8 * (rowList idx).h * val T - val z := by
      have hk2 : k ≤ (n2 * U) / (2 * P) := min_le_right _ _
      have h1 : (k : ℝ) ≤ ((n2 * U : ℤ) : ℝ) / (2 * P : ℤ) :=
        (by exact_mod_cast hk2 : (k : ℝ) ≤ (((n2 * U) / (2 * P) : ℤ) : ℝ)).trans
          (int_floor_div_le (n2 * U) (by omega))
      have h2 : 2 * val k * val P ≤ val n2 := by
        have h2P : (0 : ℝ) < 2 * P := by exact_mod_cast (show 0 < 2 * P by omega)
        push_cast at h1
        have hm := (le_div_iff₀ h2P).mp h1
        unfold val
        have : 2 * ((k : ℝ) / U) * (P / U) = (k : ℝ) * (2 * P) / (U * U) := by ring
        rw [this, div_le_div_iff₀ (mul_pos hUr hUr) hUr]; nlinarith
      have hTsq : val T ^ 2 ≤ val P := by rw [sq]; exact le_val_up T T
      have hk_nn : 0 ≤ val k := Fixed.val_nonneg.mpr hk_pos.le
      have hn2_le : val n2 ≤ 8 * (rowList idx).h * val T - val z := by
        dsimp only [n2]; rw [val_sub_eq, ← hp1]; linarith [val_dn_le par.1 T]
      nlinarith
    -- Convexity of t' ↦ 2 * val k * t'^2 - 8 * h * t' + val z on [val t, val T]
    have hq_t' : 2 * val k * t' ^ 2 ≤ 8 * (rowList idx).h * t' - val z := by
      rcases (htl.trans htr).eq_or_lt with heq | hlt
      · have : t' = val t := by linarith
        rw [this]; exact hq_t
      · set θ := (t' - val t) / (val T - val t)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have ht'_eq : t' = (1 - θ) * val t + θ * val T := by
          dsimp only [θ]; field_simp [(show val T - val t ≠ 0 by linarith)]; ring
        have hconv : t' ^ 2 ≤ (1 - θ) * val t ^ 2 + θ * val T ^ 2 := by
          rw [ht'_eq]
          nlinarith [sq_nonneg (val t - val T), mul_nonneg (sub_nonneg.mpr hθ1) hθ0]
        have hk_nn : 0 ≤ val k := Fixed.val_nonneg.mpr hk_pos.le
        have hmul := mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 2 * val k)
        have hcomb : (1 - θ) * (2 * val k * val t ^ 2) + θ * (2 * val k * val T ^ 2) ≤
            (1 - θ) * (8 * (rowList idx).h * val t - val z) + θ * (8 * (rowList idx).h * val T - val z) :=
          add_le_add (mul_le_mul_of_nonneg_left hq_t (by linarith)) (mul_le_mul_of_nonneg_left hq_T hθ0)
        have hlhs_eq : 2 * val k * ((1 - θ) * val t ^ 2 + θ * val T ^ 2) =
            (1 - θ) * (2 * val k * val t ^ 2) + θ * (2 * val k * val T ^ 2) := by ring
        have hrhs_eq : 8 * (rowList idx).h * t' - val z =
            (1 - θ) * (8 * (rowList idx).h * val t - val z) + θ * (8 * (rowList idx).h * val T - val z) := by
          rw [ht'_eq]; ring
        linarith only [hmul, hcomb, hlhs_eq, hrhs_eq]
    linarith

inductive CoverTree where
  | empty
  | constLeaf (rIdx : Option (Fin 11)) (tIdx : Nat) (i1 j1 i2 j2 : Fin 9)
  | linLeaf (rIdx : Option (Fin 11)) (tIdx : Nat) (i1 j1 i2 j2 : Fin 9) (w0 : ℤ)
  | cutT (mid : ℤ) (lo hi : CoverTree)
  | cutX (mid : ℤ) (lo hi : CoverTree)
  | cutY (mid : ℤ) (lo hi : CoverTree)
  deriving Repr

/-- Computable kernel-verifiable checker for `CoverTree`. -/
def CoverTree.check (utab : Fin 10 → Fin 10 → ℤ) (tans : Nat → IntTangent)
    (b : Box) : CoverTree → Bool
  | .empty =>
    let p_lo := dn b.t b.t
    let X := min b.X (E0_int - p_lo)
    let Y := min b.Y (E0_int - p_lo)
    decide (0 ≤ b.t) && decide (b.x > X ∨ b.y > Y ∨ b.x > Y)
  | .constLeaf rIdx tIdx i1 j1 i2 j2 =>
    let p_lo := dn b.t b.t
    let X := min b.X (E0_int - p_lo)
    let Y := min b.Y (E0_int - p_lo)
    let P := up b.T b.T
    let V := X + Y
    let k := certK b.t b.T X Y rIdx
    let tg := tans tIdx
    let f0_lo := tg.c0 - up tg.c1 (V + P)
    let wV := U + up k V
    let den_c := up wV wV + 2 * up k P
    let f1_lo := ((k - K0_int) * U) / den_c
    let rhs := uCellHi utab i1 j1 (b.x + p_lo) b.y + uCellHi utab i2 j2 (b.y + p_lo) b.x
    decide (0 ≤ b.t) && decide (b.T ≤ Z0_int) &&
    decide (0 ≤ b.x) && decide (0 ≤ b.y) &&
    decide (b.x ≤ X) && decide (b.y ≤ Y) &&
    decide (K0_int ≤ k) &&
    decide (tg.u == 0 ∨ V + P ≤ tg.z_max) &&
    decide (meshInt i1.castSucc ≤ b.x + p_lo) && decide (b.x + p_lo ≤ meshInt i1.succ) &&
    decide (meshInt j1.castSucc ≤ b.y) && decide (b.y ≤ meshInt j1.succ) &&
    decide (meshInt i2.castSucc ≤ b.y + p_lo) && decide (b.y + p_lo ≤ meshInt i2.succ) &&
    decide (meshInt j2.castSucc ≤ b.x) && decide (b.x ≤ meshInt j2.succ) &&
    decide (rhs < f0_lo + f1_lo)
  | .linLeaf rIdx tIdx i1 j1 i2 j2 w0 =>
    let p_lo := dn b.t b.t
    let X := min b.X (E0_int - p_lo)
    let Y := min b.Y (E0_int - p_lo)
    let P := up b.T b.T
    let V := X + Y
    let k := certK b.t b.T X Y rIdx
    let tg := tans tIdx
    let c_hi := 2 * up k P
    let D_ex := w0 * w0 + c_hi * U
    let A1_lo := ((k - K0_int) * (U * U * (D_ex + 2 * w0 * (w0 - U)))) / (D_ex * D_ex)
    let B1_hi := ceilDiv ((k - K0_int) * 2 * w0 * k * U * U) (D_ex * D_ex)
    let A_tot := tg.c0 - up tg.c1 P + A1_lo
    let B_tot := tg.c1 + B1_hi
    let okCorner (xx yy : ℤ) : Bool :=
      decide (uCellHi utab i1 j1 (xx + p_lo) yy + uCellHi utab i2 j2 (yy + p_lo) xx <
        A_tot - up B_tot (xx + yy))
    decide (0 ≤ b.t) && decide (b.T ≤ Z0_int) &&
    decide (0 ≤ b.x) && decide (0 ≤ b.y) &&
    decide (b.x ≤ X) && decide (b.y ≤ Y) &&
    decide (K0_int ≤ k) &&
    decide (U ≤ w0) && decide (c_hi ≤ 3 * U) &&
    decide (tg.u == 0 ∨ V + P ≤ tg.z_max) &&
    decide (meshInt i1.castSucc ≤ b.x + p_lo) && decide (X + p_lo ≤ meshInt i1.succ) &&
    decide (meshInt j1.castSucc ≤ b.y) && decide (Y ≤ meshInt j1.succ) &&
    decide (meshInt i2.castSucc ≤ b.y + p_lo) && decide (Y + p_lo ≤ meshInt i2.succ) &&
    decide (meshInt j2.castSucc ≤ b.x) && decide (X ≤ meshInt j2.succ) &&
    okCorner b.x b.y && okCorner b.x Y && okCorner X b.y && okCorner X Y
  | .cutT mid lo hi =>
    lo.check utab tans { b with T := mid } && hi.check utab tans { b with t := mid }
  | .cutX mid lo hi =>
    lo.check utab tans { b with X := mid } && hi.check utab tans { b with x := mid }
  | .cutY mid lo hi =>
    lo.check utab tans { b with Y := mid } && hi.check utab tans { b with y := mid }

private lemma bilin_affine_corners (Utab : Fin 10 → Fin 10 → ℝ) (i1 j1 i2 j2 : Fin 9)
    (A B p x0 x1 y0 y1 α β : ℝ) :
    let Φ (xx yy : ℝ) : ℝ :=
      (A - B * (xx + yy)) -
      (bilinEval meshReal Utab i1 j1 (xx + p) yy + bilinEval meshReal Utab i2 j2 (yy + p) xx)
    Φ ((1 - α) * x0 + α * x1) ((1 - β) * y0 + β * y1) =
      (1 - α) * ((1 - β) * Φ x0 y0 + β * Φ x0 y1) +
      α * ((1 - β) * Φ x1 y0 + β * Φ x1 y1) := by
  intro Φ
  dsimp only [Φ, bilinEval]
  have hdi1 : meshReal i1.succ - meshReal i1.castSucc ≠ 0 := (sub_pos.mpr (meshReal_inc i1)).ne'
  have hdj1 : meshReal j1.succ - meshReal j1.castSucc ≠ 0 := (sub_pos.mpr (meshReal_inc j1)).ne'
  have hdi2 : meshReal i2.succ - meshReal i2.castSucc ≠ 0 := (sub_pos.mpr (meshReal_inc i2)).ne'
  have hdj2 : meshReal j2.succ - meshReal j2.castSucc ≠ 0 := (sub_pos.mpr (meshReal_inc j2)).ne'
  field_simp [hdi1, hdj1, hdi2, hdj2]; ring

set_option maxHeartbeats 800000 in
theorem CoverTree.sound {utab : Fin 10 → Fin 10 → ℤ} {tans : Nat → IntTangent}
    (hmono : checkUtabMono utab = true)
    (htans : ∀ n, checkTangent (tans n) = true)
    (b : Box) (tr : CoverTree) (h : tr.check utab tans b = true) :
    b.Covered (UfnOf fun r s => val (utab r s)) := by
  have hU_anti : ∀ {E₁ E₂ y₁ y₂ : ℝ}, 0 ≤ E₁ → E₁ ≤ E₂ → E₂ ≤ 49 / 100 →
      0 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 49 / 100 →
      UfnOf (fun r s => val (utab r s)) E₂ y₂ ≤ UfnOf (fun r s => val (utab r s)) E₁ y₁ := by
    unfold checkUtabMono at hmono
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmono
    exact UfnOf_anti
      (fun i j => Fixed.val_le.mpr (hmono.1 i (List.mem_finRange i) j (List.mem_finRange j)))
      (fun i j => Fixed.val_le.mpr (hmono.2 i (List.mem_finRange i) j (List.mem_finRange j)))
  induction tr generalizing b with
  | empty =>
    intro t' x' y' B' hdom hin
    simp only [CoverTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht0, hemp⟩ := h
    have hp_lo : val (dn b.t b.t) ≤ t' ^ 2 := by
      have h1 : val (dn b.t b.t) ≤ val b.t * val b.t := val_dn_le b.t b.t
      have ht0_r : 0 ≤ val b.t := Fixed.val_nonneg.mpr ht0
      nlinarith [hin.1]
    exfalso
    have hX : x' ≤ val (min b.X (E0_int - dn b.t b.t)) := by
      rw [val_min]
      refine le_min hin.2.2.2.1 ?_
      rw [val_sub_eq, val_E0]; linarith [hdom.2.2.2.2.1]
    have hY : y' ≤ val (min b.Y (E0_int - dn b.t b.t)) := by
      rw [val_min]
      refine le_min hin.2.2.2.2.2 ?_
      rw [val_sub_eq, val_E0]; linarith [hdom.2.2.2.2.2.1]
    rcases hemp with h1 | h2 | h3
    · linarith [val_lt_of_int h1, hin.2.2.1]
    · linarith [val_lt_of_int h2, hin.2.2.2.2.1]
    · linarith [val_lt_of_int h3, hin.2.2.1, hdom.2.2.2.1]
  | constLeaf rIdx tIdx i1 j1 i2 j2 =>
    intro t' x' y' B' hdom hin
    simp only [CoverTree.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht0, hT_le⟩, hx0⟩, hy0⟩, hxX⟩, hyY⟩, hk_ge⟩, htg_ok⟩,
      hi1l⟩, hi1r⟩, hj1l⟩, hj1r⟩, hi2l⟩, hi2r⟩, hj2l⟩, hj2r⟩, hgap⟩ := h
    set p_lo := dn b.t b.t
    set X := min b.X (E0_int - p_lo)
    set Y := min b.Y (E0_int - p_lo)
    set P := up b.T b.T
    set V := X + Y
    set k := certK b.t b.T X Y rIdx
    set tg := tans tIdx
    have hUr : (0 : ℝ) < U := Fixed.unit_pos
    have hp_lo_le : val p_lo ≤ t' ^ 2 := by
      have h1 : val p_lo ≤ val b.t * val b.t := val_dn_le b.t b.t
      have ht0_r : 0 ≤ val b.t := Fixed.val_nonneg.mpr ht0
      nlinarith [hin.1]
    have hP_ge : t' ^ 2 ≤ val P := by
      have h1 : t' ^ 2 ≤ val b.T * val b.T := by nlinarith [hin.2.1, hdom.1]
      exact h1.trans (le_val_up b.T b.T)
    have hX_ge : x' ≤ val X := by
      rw [val_min]; refine le_min hin.2.2.2.1 ?_
      rw [val_sub_eq, val_E0]; linarith [hdom.2.2.2.2.1]
    have hY_ge : y' ≤ val Y := by
      rw [val_min]; refine le_min hin.2.2.2.2.2 ?_
      rw [val_sub_eq, val_E0]; linarith [hdom.2.2.2.2.2.1]
    have hk_r_ge : 164 / 100 ≤ val k := val_K0 ▸ Fixed.val_le.mpr hk_ge
    have hk_pos_i : 0 < k := by
      have : 0 < K0_int := by unfold K0_int U Fixed.unit; decide
      omega
    have hk_val := certK_valid ht0 hT_le hk_pos_i hdom hin.1 hin.2.1 hX_ge hY_ge
    refine ⟨val k, hk_r_ge, hk_val, ?_⟩
    -- Upper bound RHS using antitonicity of UfnOf + uCellHi
    have hxp_le : val (b.x + p_lo) ≤ x' + t' ^ 2 := by rw [val_add_eq]; linarith [hin.2.2.1]
    have hyp_le : val (b.y + p_lo) ≤ y' + t' ^ 2 := by rw [val_add_eq]; linarith [hin.2.2.2.2.1]
    have hp_lo_nn : 0 ≤ val p_lo := Fixed.val_nonneg.mpr (Int.ediv_nonneg (mul_nonneg ht0 ht0) Fixed.unit_z.le)
    have hxp_nn : 0 ≤ val (b.x + p_lo) := by rw [val_add_eq]; linarith [Fixed.val_nonneg.mpr hx0]
    have hyp_nn : 0 ≤ val (b.y + p_lo) := by rw [val_add_eq]; linarith [Fixed.val_nonneg.mpr hy0]
    have hrhs1 : UfnOf (fun r s => val (utab r s)) (x' + t' ^ 2) y' ≤
        val (uCellHi utab i1 j1 (b.x + p_lo) b.y) := by
      refine (hU_anti hxp_nn hxp_le hdom.2.2.2.2.1 (Fixed.val_nonneg.mpr hy0) hin.2.2.2.2.1
        (by linarith [hdom.2.2.2.2.2.1, sq_nonneg t'])).trans ?_
      rw [← bilinEval_eq_UfnOf _ (Fixed.val_le.mpr hi1l) (Fixed.val_le.mpr hi1r)
            (Fixed.val_le.mpr hj1l) (Fixed.val_le.mpr hj1r)]
      exact bilinEval_le_uCellHi utab i1 j1 (b.x + p_lo) b.y
    have hrhs2 : UfnOf (fun r s => val (utab r s)) (y' + t' ^ 2) x' ≤
        val (uCellHi utab i2 j2 (b.y + p_lo) b.x) := by
      refine (hU_anti hyp_nn hyp_le hdom.2.2.2.2.2.1 (Fixed.val_nonneg.mpr hx0) hin.2.2.1
        (by linarith [hdom.2.2.2.2.1, sq_nonneg t'])).trans ?_
      rw [← bilinEval_eq_UfnOf _ (Fixed.val_le.mpr hi2l) (Fixed.val_le.mpr hi2r)
            (Fixed.val_le.mpr hj2l) (Fixed.val_le.mpr hj2r)]
      exact bilinEval_le_uCellHi utab i2 j2 (b.y + p_lo) b.x
    -- Lower bound f0(x' + y' + t'^2) via checkTangent_sound
    have hz_pos : 0 < x' + y' + t' ^ 2 := by nlinarith [hdom.1, hdom.2.2.1, hdom.2.2.2.1]
    have hz_le_VP : x' + y' + t' ^ 2 ≤ val (V + P) := by
      rw [val_add_eq]; dsimp only [V]; rw [val_add_eq]; linarith
    have htg_cond : tg.u = 0 ∨ x' + y' + t' ^ 2 ≤ val tg.z_max := by
      rcases htg_ok with hu0 | hle
      · left; exact hu0
      · right; exact hz_le_VP.trans (Fixed.val_le.mpr hle)
    have hf0 := checkTangent_sound (htans tIdx) hz_pos htg_cond
    have hc1_nn : 0 ≤ val tg.c1 := checkTangent_c1_nonneg (htans tIdx)
    have hf0_lo : val (tg.c0 - up tg.c1 (V + P)) ≤
        Real.log (1 + 2 * (164 / 100) * (x' + y' + t' ^ 2)) / (2 * (x' + y' + t' ^ 2)) := by
      rw [val_sub_eq]
      have h1 : val tg.c1 * (x' + y' + t' ^ 2) ≤ val tg.c1 * val (V + P) :=
        mul_le_mul_of_nonneg_left hz_le_VP hc1_nn
      linarith [le_val_up tg.c1 (V + P)]
    -- Lower bound f1(x'+y', t'^2)
    set wV := U + up k V
    set den_c := up wV wV + 2 * up k P
    have hV_ge : x' + y' ≤ val V := by dsimp only [V]; rw [val_add_eq]; linarith
    have hwV_ge : 1 + val k * (x' + y') ≤ val wV := by
      dsimp only [wV]; rw [val_add_eq, val_U]
      have : val k * (x' + y') ≤ val k * val V :=
        mul_le_mul_of_nonneg_left hV_ge (by linarith)
      linarith [le_val_up k V]
    have hden_le : (1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2 ≤ val den_c := by
      dsimp only [den_c]; rw [val_add_eq]
      have h1 : (1 + val k * (x' + y')) ^ 2 ≤ val (up wV wV) := by
        have hnn : 0 ≤ 1 + val k * (x' + y') := by nlinarith [hdom.2.2.1, hdom.2.2.2.1]
        have : (1 + val k * (x' + y')) ^ 2 ≤ val wV * val wV := by nlinarith
        exact this.trans (le_val_up wV wV)
      have h2 : 2 * val k * t' ^ 2 ≤ val (2 * up k P) := by
        have : val (2 * up k P) = 2 * val (up k P) := by unfold val; push_cast; ring
        rw [this]; nlinarith [le_val_up k P]
      linarith
    have hden_pos_r : 0 < (1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2 := by
      nlinarith [hdom.1, hdom.2.2.1, hdom.2.2.2.1]
    have hden_c_pos : 0 < den_c := Fixed.val_pos.mp (hden_pos_r.trans_le hden_le)
    have hf1_lo : val (((k - K0_int) * U) / den_c) ≤
        (val k - 164 / 100) / ((1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2) := by
      have h1 : val (((k - K0_int) * U) / den_c) ≤ (val k - 164 / 100) / val den_c := by
        have hfl := int_floor_div_le ((k - K0_int) * U) hden_c_pos
        have hdiv := div_le_div_of_nonneg_right hfl hUr.le
        refine hdiv.trans_eq ?_
        rw [← val_K0]; unfold val; push_cast
        have hdc : (den_c : ℝ) ≠ 0 := by exact_mod_cast hden_c_pos.ne'
        field_simp [hUr.ne', hdc]
      exact h1.trans (div_le_div_of_nonneg_left (by linarith) hden_pos_r hden_le)
    have hgap_r := val_lt_of_int hgap
    rw [val_add_eq, val_add_eq] at hgap_r
    linarith
  | linLeaf rIdx tIdx i1 j1 i2 j2 w0 =>
    intro t' x' y' B' hdom hin
    simp only [CoverTree.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht0, hT_le⟩, hx0⟩, hy0⟩, hxX⟩, hyY⟩, hk_ge⟩, hw0_ge⟩, hc_le3⟩,
      htg_ok⟩, hi1l⟩, hi1r⟩, hj1l⟩, hj1r⟩, hi2l⟩, hi2r⟩, hj2l⟩, hj2r⟩,
      hc00⟩, hc01⟩, hc10⟩, hc11⟩ := h
    set p_lo := dn b.t b.t
    set X := min b.X (E0_int - p_lo)
    set Y := min b.Y (E0_int - p_lo)
    set P := up b.T b.T
    set V := X + Y
    set k := certK b.t b.T X Y rIdx
    set tg := tans tIdx
    set c_hi := 2 * up k P
    set D_ex := w0 * w0 + c_hi * U
    set A1_lo := ((k - K0_int) * (U * U * (D_ex + 2 * w0 * (w0 - U)))) / (D_ex * D_ex)
    set B1_hi := ceilDiv ((k - K0_int) * 2 * w0 * k * U * U) (D_ex * D_ex)
    set A_tot := tg.c0 - up tg.c1 P + A1_lo
    set B_tot := tg.c1 + B1_hi
    have hUr : (0 : ℝ) < U := Fixed.unit_pos
    have hp_lo_le : val p_lo ≤ t' ^ 2 := by
      have h1 : val p_lo ≤ val b.t * val b.t := val_dn_le b.t b.t
      have ht0_r : 0 ≤ val b.t := Fixed.val_nonneg.mpr ht0
      nlinarith [hin.1]
    have hP_ge : t' ^ 2 ≤ val P := by
      have h1 : t' ^ 2 ≤ val b.T * val b.T := by nlinarith [hin.2.1, hdom.1]
      exact h1.trans (le_val_up b.T b.T)
    have hX_ge : x' ≤ val X := by
      rw [val_min]; refine le_min hin.2.2.2.1 ?_
      rw [val_sub_eq, val_E0]; linarith [hdom.2.2.2.2.1]
    have hY_ge : y' ≤ val Y := by
      rw [val_min]; refine le_min hin.2.2.2.2.2 ?_
      rw [val_sub_eq, val_E0]; linarith [hdom.2.2.2.2.2.1]
    have hk_r_ge : 164 / 100 ≤ val k := val_K0 ▸ Fixed.val_le.mpr hk_ge
    have hk_pos_i : 0 < k := by
      have : 0 < K0_int := by unfold K0_int U Fixed.unit; decide
      omega
    have hk_val := certK_valid ht0 hT_le hk_pos_i hdom hin.1 hin.2.1 hX_ge hY_ge
    refine ⟨val k, hk_r_ge, hk_val, ?_⟩
    -- Step A: Lower bound f0 + f1 by affine function `val A_tot - val B_tot * (x' + y')`!
    have hz_pos : 0 < x' + y' + t' ^ 2 := by nlinarith [hdom.1, hdom.2.2.1, hdom.2.2.2.1]
    have hz_le_VP : x' + y' + t' ^ 2 ≤ val (V + P) := by
      rw [val_add_eq]; dsimp only [V]; rw [val_add_eq]; linarith
    have htg_cond : tg.u = 0 ∨ x' + y' + t' ^ 2 ≤ val tg.z_max := by
      rcases htg_ok with hu0 | hle
      · left; exact hu0
      · right; exact hz_le_VP.trans (Fixed.val_le.mpr hle)
    have hf0 := checkTangent_sound (htans tIdx) hz_pos htg_cond
    -- Wait: we need `val tg.c1 ≥ 0` (to bound `val tg.c1 * t'^2 ≤ val tg.c1 * val P`)!
    -- We will add `decide (0 ≤ tg.c1)` to `checkTangent` so this is immediate!
    have hc1_nn : 0 ≤ val tg.c1 := checkTangent_c1_nonneg (htans tIdx)
    have hf0_aff : val (tg.c0 - up tg.c1 P) - val tg.c1 * (x' + y') ≤
        Real.log (1 + 2 * (164 / 100) * (x' + y' + t' ^ 2)) / (2 * (x' + y' + t' ^ 2)) := by
      rw [val_sub_eq]
      have h1 : val tg.c1 * t' ^ 2 ≤ val tg.c1 * val P := mul_le_mul_of_nonneg_left hP_ge hc1_nn
      linarith [le_val_up tg.c1 P]
    -- Lower bound f1(x'+y', t'^2) by `val A1_lo - val B1_hi * (x' + y')` using inv_sq_add_tangent!
    have hw_ge1 : 1 ≤ 1 + val k * (x' + y') := by nlinarith [hdom.2.2.1, hdom.2.2.2.1]
    have hw0_ge1 : 1 ≤ val w0 := val_U ▸ Fixed.val_le.mpr hw0_ge
    have hc_hi_ge : 2 * val k * t' ^ 2 ≤ val c_hi := by
      have h1 : val c_hi = 2 * val (up k P) := by dsimp only [c_hi]; unfold val; push_cast; ring
      rw [h1]; nlinarith [le_val_up k P]
    have hc_hi_nn : 0 ≤ val c_hi := (by nlinarith [hdom.1] : 0 ≤ 2 * val k * t' ^ 2).trans hc_hi_ge
    have hc_hi_le3 : val c_hi ≤ 3 := by
      have h3 : val (3 * U) = 3 := by unfold val U Fixed.unit; norm_num
      exact (Fixed.val_le.mpr hc_le3).trans_eq h3
    have hf1_c : 1 / ((1 + val k * (x' + y')) ^ 2 + val c_hi) ≤
        1 / ((1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2) :=
      one_div_le_one_div_of_le (by nlinarith [hdom.1]) (by linarith)
    have htan1 := inv_sq_add_tangent hw_ge1 hw0_ge1 hc_hi_nn hc_hi_le3
    have hD_pos_i : 0 < D_ex := by
      have hU_p := Fixed.unit_z
      have hc_i_nn : 0 ≤ c_hi := Fixed.val_nonneg.mp hc_hi_nn
      nlinarith
    have hD_r : val w0 ^ 2 + val c_hi = (D_ex : ℝ) / (U : ℝ) ^ 2 := by
      dsimp only [D_ex]; unfold val; push_cast; field_simp [hUr.ne']
    have hA1_le : val A1_lo ≤
        (val k - 164 / 100) * (1 / (val w0 ^ 2 + val c_hi) +
          2 * val w0 * (val w0 - 1) / (val w0 ^ 2 + val c_hi) ^ 2) := by
      have hfl := int_floor_div_le ((k - K0_int) * (U * U * (D_ex + 2 * w0 * (w0 - U)))) (mul_pos hD_pos_i hD_pos_i)
      have hdiv := div_le_div_of_nonneg_right hfl hUr.le
      refine hdiv.trans_eq ?_
      rw [hD_r, ← val_K0]; unfold val; push_cast
      have hDr : (D_ex : ℝ) ≠ 0 := by exact_mod_cast hD_pos_i.ne'
      field_simp [hUr.ne', hDr]
    have hB1_ge : (val k - 164 / 100) * (2 * val w0 * val k / (val w0 ^ 2 + val c_hi) ^ 2) ≤
        val B1_hi := by
      have hcl := int_le_ceilDiv ((k - K0_int) * 2 * w0 * k * U * U) (mul_pos hD_pos_i hD_pos_i)
      have hdiv := div_le_div_of_nonneg_right hcl hUr.le
      refine Eq.trans_le ?_ hdiv
      rw [hD_r, ← val_K0]; unfold val; push_cast
      have hDr : (D_ex : ℝ) ≠ 0 := by exact_mod_cast hD_pos_i.ne'
      field_simp [hUr.ne', hDr]
    have hf1_aff : val A1_lo - val B1_hi * (x' + y') ≤
        (val k - 164 / 100) / ((1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (htan1.trans hf1_c) (by linarith only [hk_r_ge] : 0 ≤ val k - 164 / 100)
      have hrew : (val k - 164 / 100) * (1 / (val w0 ^ 2 + val c_hi) -
            2 * val w0 * (1 + val k * (x' + y') - val w0) / (val w0 ^ 2 + val c_hi) ^ 2) =
          (val k - 164 / 100) * (1 / (val w0 ^ 2 + val c_hi) +
            2 * val w0 * (val w0 - 1) / (val w0 ^ 2 + val c_hi) ^ 2) -
          ((val k - 164 / 100) * (2 * val w0 * val k / (val w0 ^ 2 + val c_hi) ^ 2)) * (x' + y') := by
        ring
      have hxy_nn : 0 ≤ x' + y' := add_nonneg hdom.2.2.1 (hdom.2.2.1.trans hdom.2.2.2.1)
      have hmul_div : (val k - 164 / 100) * (1 / ((1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2)) =
          (val k - 164 / 100) / ((1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2) := by ring
      have hB_mul := mul_le_mul_of_nonneg_right hB1_ge hxy_nn
      linarith only [h1, hrew, hmul_div, hA1_le, hB_mul]
    have hlhs_aff : val A_tot - val B_tot * (x' + y') ≤
        Real.log (1 + 2 * (164 / 100) * (x' + y' + t' ^ 2)) / (2 * (x' + y' + t' ^ 2)) +
        (val k - 164 / 100) / ((1 + val k * (x' + y')) ^ 2 + 2 * val k * t' ^ 2) := by
      have hAt : val A_tot = val (tg.c0 - up tg.c1 P) + val A1_lo := val_add_eq _ _
      have hBt : val B_tot = val tg.c1 + val B1_hi := val_add_eq _ _
      rw [hAt, hBt]
      have hmul : (val tg.c1 + val B1_hi) * (x' + y') = val tg.c1 * (x' + y') + val B1_hi * (x' + y') := by ring
      linarith only [hf0_aff, hf1_aff, hmul]
    -- Step B: Upper bound RHS by bilinear expression on `[b.x, X] × [b.y, Y]`
    have hp_lo_nn : 0 ≤ val p_lo := Fixed.val_nonneg.mpr (Int.ediv_nonneg (mul_nonneg ht0 ht0) Fixed.unit_z.le)
    have hxp_le : x' + val p_lo ≤ x' + t' ^ 2 := by linarith
    have hyp_le : y' + val p_lo ≤ y' + t' ^ 2 := by linarith
    have hxp_nn : 0 ≤ x' + val p_lo := add_nonneg hdom.2.2.1 hp_lo_nn
    have hyp_nn : 0 ≤ y' + val p_lo := add_nonneg (hdom.2.2.1.trans hdom.2.2.2.1) hp_lo_nn
    have hU_le : UfnOf (fun r s => val (utab r s)) (x' + t' ^ 2) y' +
        UfnOf (fun r s => val (utab r s)) (y' + t' ^ 2) x' ≤
        bilinEval meshReal (fun r s => val (utab r s)) i1 j1 (x' + val p_lo) y' +
        bilinEval meshReal (fun r s => val (utab r s)) i2 j2 (y' + val p_lo) x' := by
      have h1 := hU_anti hxp_nn hxp_le hdom.2.2.2.2.1 (hdom.2.2.1.trans hdom.2.2.2.1) le_rfl
        (by linarith [hdom.2.2.2.2.2.1, sq_nonneg t'])
      have h2 := hU_anti hyp_nn hyp_le hdom.2.2.2.2.2.1 hdom.2.2.1 le_rfl
        (by linarith [hdom.2.2.2.2.1, sq_nonneg t'])
      have hb1 := bilinEval_eq_UfnOf (fun r s => val (utab r s))
        (i := i1) (j := j1) (E := x' + val p_lo) (y := y')
        ((Fixed.val_le.mpr hi1l).trans (by rw [val_add_eq]; linarith [hin.2.2.1]))
        ((by rw [val_add_eq]; linarith only [hX_ge] : x' + val p_lo ≤ val (X + p_lo)).trans (Fixed.val_le.mpr hi1r))
        ((Fixed.val_le.mpr hj1l).trans hin.2.2.2.2.1)
        (hY_ge.trans (Fixed.val_le.mpr hj1r))
      have hb2 := bilinEval_eq_UfnOf (fun r s => val (utab r s))
        (i := i2) (j := j2) (E := y' + val p_lo) (y := x')
        ((Fixed.val_le.mpr hi2l).trans (by rw [val_add_eq]; linarith [hin.2.2.2.2.1]))
        ((by rw [val_add_eq]; linarith only [hY_ge] : y' + val p_lo ≤ val (Y + p_lo)).trans (Fixed.val_le.mpr hi2r))
        ((Fixed.val_le.mpr hj2l).trans hin.2.2.1)
        (hX_ge.trans (Fixed.val_le.mpr hj2r))
      linarith
    -- Step C: Bilinear interpolation at the 4 corners!
    let Φ (xx yy : ℝ) : ℝ :=
      (val A_tot - val B_tot * (xx + yy)) -
      (bilinEval meshReal (fun r s => val (utab r s)) i1 j1 (xx + val p_lo) yy +
       bilinEval meshReal (fun r s => val (utab r s)) i2 j2 (yy + val p_lo) xx)
    have hcorner : ∀ (xx yy : ℤ),
        uCellHi utab i1 j1 (xx + p_lo) yy + uCellHi utab i2 j2 (yy + p_lo) xx <
          A_tot - up B_tot (xx + yy) →
        0 < Φ (val xx) (val yy) := by
      intro xx yy hc
      have hcr := val_lt_of_int hc
      rw [val_add_eq, val_sub_eq] at hcr
      have hb1 := bilinEval_le_uCellHi utab i1 j1 (xx + p_lo) yy
      have hb2 := bilinEval_le_uCellHi utab i2 j2 (yy + p_lo) xx
      have hup := le_val_up B_tot (xx + yy)
      rw [val_add_eq xx p_lo] at hb1
      rw [val_add_eq yy p_lo] at hb2
      rw [val_add_eq xx yy] at hup
      dsimp only [Φ]; linarith only [hcr, hb1, hb2, hup]
    have hp00 : 0 < Φ (val b.x) (val b.y) := hcorner b.x b.y hc00
    have hp01 : 0 < Φ (val b.x) (val Y) := hcorner b.x Y hc01
    have hp10 : 0 < Φ (val X) (val b.y) := hcorner X b.y hc10
    have hp11 : 0 < Φ (val X) (val Y) := hcorner X Y hc11
    have hα_ex : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ x' = (1 - α) * val b.x + α * val X := by
      rcases (Fixed.val_le.mpr hxX).eq_or_lt with heq | hlt
      · exact ⟨0, le_rfl, zero_le_one, by linarith only [hin.2.2.1, hX_ge, heq]⟩
      · refine ⟨(x' - val b.x) / (val X - val b.x), div_nonneg (by linarith only [hin.2.2.1]) (by linarith only [hlt]),
          (div_le_one (by linarith only [hlt])).mpr (by linarith only [hX_ge]), ?_⟩
        field_simp [(show val X - val b.x ≠ 0 by linarith only [hlt])]; ring
    have hβ_ex : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ y' = (1 - β) * val b.y + β * val Y := by
      rcases (Fixed.val_le.mpr hyY).eq_or_lt with heq | hlt
      · exact ⟨0, le_rfl, zero_le_one, by linarith only [hin.2.2.2.2.1, hY_ge, heq]⟩
      · refine ⟨(y' - val b.y) / (val Y - val b.y), div_nonneg (by linarith only [hin.2.2.2.2.1]) (by linarith only [hlt]),
          (div_le_one (by linarith only [hlt])).mpr (by linarith only [hY_ge]), ?_⟩
        field_simp [(show val Y - val b.y ≠ 0 by linarith only [hlt])]; ring
    obtain ⟨α, hα0, hα1, hx_eq⟩ := hα_ex
    obtain ⟨β, hβ0, hβ1, hy_eq⟩ := hβ_ex
    have hΦ_pos : 0 < Φ x' y' := by
      have hΦ_id : Φ ((1 - α) * val b.x + α * val X) ((1 - β) * val b.y + β * val Y) =
          (1 - α) * ((1 - β) * Φ (val b.x) (val b.y) + β * Φ (val b.x) (val Y)) +
          α * ((1 - β) * Φ (val X) (val b.y) + β * Φ (val X) (val Y)) :=
        bilin_affine_corners (fun r s => val (utab r s)) i1 j1 i2 j2
          (val A_tot) (val B_tot) (val p_lo) (val b.x) (val X) (val b.y) (val Y) α β
      rw [hx_eq, hy_eq, hΦ_id]
      have h1 : 0 < (1 - β) * Φ (val b.x) (val b.y) + β * Φ (val b.x) (val Y) := by
        rcases hβ0.eq_or_lt with rfl | hβp
        · linarith only [hp00]
        · nlinarith only [hp00, hp01, hβp, hβ1]
      have h2 : 0 < (1 - β) * Φ (val X) (val b.y) + β * Φ (val X) (val Y) := by
        rcases hβ0.eq_or_lt with rfl | hβp
        · linarith only [hp10]
        · nlinarith only [hp10, hp11, hβp, hβ1]
      rcases hα0.eq_or_lt with rfl | hαp
      · linarith only [h1]
      · nlinarith only [h1, h2, hαp, hα1]
    dsimp only [Φ] at hΦ_pos
    linarith only [hlhs_aff, hU_le, hΦ_pos]
  | cutT mid lo hi ihlo ihhi =>
    simp only [CoverTree.check, Bool.and_eq_true] at h
    intro t' x' y' B' hdom hin
    rcases le_total t' (val mid) with hle | hge
    · exact ihlo _ h.1 t' x' y' B' hdom ⟨hin.1, hle, hin.2.2⟩
    · exact ihhi _ h.2 t' x' y' B' hdom ⟨hge, hin.2.1, hin.2.2⟩
  | cutX mid lo hi ihlo ihhi =>
    simp only [CoverTree.check, Bool.and_eq_true] at h
    intro t' x' y' B' hdom hin
    rcases le_total x' (val mid) with hle | hge
    · exact ihlo _ h.1 t' x' y' B' hdom ⟨hin.1, hin.2.1, hin.2.2.1, hle, hin.2.2.2.2⟩
    · exact ihhi _ h.2 t' x' y' B' hdom ⟨hin.1, hin.2.1, hge, hin.2.2.2.1, hin.2.2.2.2⟩
  | cutY mid lo hi ihlo ihhi =>
    simp only [CoverTree.check, Bool.and_eq_true] at h
    intro t' x' y' B' hdom hin
    rcases le_total y' (val mid) with hle | hge
    · exact ihlo _ h.1 t' x' y' B' hdom ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hin.2.2.2.2.1, hle⟩
    · exact ihhi _ h.2 t' x' y' B' hdom ⟨hin.1, hin.2.1, hin.2.2.1, hin.2.2.2.1, hge, hin.2.2.2.2.2⟩

end Cert
end Low
end Lieb
