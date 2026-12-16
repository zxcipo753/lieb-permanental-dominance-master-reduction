module

public import LiebMasterReductionLean.EdgePredictor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Row entropy bound and reduction of Lemma 6.1 to the 4D scalar inequality

Formalizes the exact finite-subset Beta-weight representation of `baselineRow`,
the symmetrized chord bound, the two-branch lower bound for `B`, and the
edge-level scale-canceling reduction proving `TwoEnds.EdgeEntropy` from the
4D scalar edge inequality (Eq. (r6) of Section 6.1).
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace TwoEnds

section Definitions

/-- Binary entropy `H(p) = -p log p - (1 - p) log (1 - p)`. -/
def binH (p : ℝ) : ℝ := -p * log p - (1 - p) * log (1 - p)

/-- Symmetrized log-normalizer curvature `ψ(p) = [X₀(1 - p) - 2 X₀(1 - p/2)] / (3 p)`. -/
def psi (p : ℝ) : ℝ :=
  ((1 - p) * log (1 - p) - 2 * (1 - p / 2) * log (1 - p / 2)) / (3 * p)

/-- Small-share row credit `c(p) = log 2 / 3 + ψ(p) / 2`. -/
def cFn (p : ℝ) : ℝ := log 2 / 3 + psi p / 2

/-- Row credit function `F(p, s)` of Lemma 6.1. -/
def Ffn (p s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then cFn p
  else (binH s / 3 + 2 * s * (1 - s) * psi p - (1 - s) * cFn p) / s

/-- Pure scalar form of `edgeSaving M i j`. -/
def edgeSavingVal (p q h δ z : ℝ) : ℝ :=
  divPlus z (h - z) h (q - h) +
    if 2 * h > p then
      divPlus (h - z) (1 - p - δ) h (1 - p) +
        divPlus δ (1 - q - δ) (1 - p) (p - h) +
        divPlus (h - z) (1 - p - δ) (p - h) (1 - p)
    else 0

lemma edgeSaving_eq_val {b : ℕ} (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i j : Fin (b + 2)) :
    edgeSaving M i j =
      edgeSavingVal (moveProb M i) (moveProb M j) (arrowProb M i j)
        (doubleFixProb M i j) (doubleArrowProb M i j) := rfl

lemma psi_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ psi p := by
  unfold psi
  refine div_nonneg ?_ (by linarith)
  have hf : 0 < 1 - p := by linarith
  have hm : 0 < 1 - p / 2 := by linarith
  have h1 : (1 - p) * log ((1 - p / 2) / (1 - p)) ≤ (1 - p) * ((1 - p / 2) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm hf)) hf.le
  have h2 : log (1 - p / 2) ≤ (1 - p / 2) - 1 := Real.log_le_sub_one_of_pos hm
  rw [Real.log_div hm.ne' hf.ne'] at h1
  have h3 : (1 - p) * ((1 - p / 2) / (1 - p) - 1) + ((1 - p / 2) - 1) = 0 := by
    field_simp [hf.ne']; ring
  linarith

lemma log_two_lt_three_fourths : log 2 < 3 / 4 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hlt : (2 : ℝ) < exp (3 / 4) := by linarith
  have := Real.log_lt_log (by norm_num) hlt
  rwa [Real.log_exp] at this

lemma log_two_lt_one : log 2 < 1 := by
  linarith [log_two_lt_three_fourths]

lemma half_lt_log_two : (1 : ℝ) / 2 < log 2 := by
  have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h1 : (2 : ℝ)⁻¹ < (exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    convert h using 1 <;> norm_num
  have hlt : exp (1 / 2) < 2 := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp h1
  have := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at this

end Definitions

section ElementaryCalculus

/-- Helper: `r(t) = 2 m t / (m^2 - t^2) - (log (m + t) - log (m - t)) ≥ 0` on `[0, m)`. -/
private lemma ratio_aux_nonneg {m t : ℝ} (hm : 0 < m) (ht0 : 0 ≤ t) (htm : t < m) :
    0 ≤ 2 * m * t / (m ^ 2 - t ^ 2) - (log (m + t) - log (m - t)) := by
  let r : ℝ → ℝ := fun u => 2 * m * u / (m ^ 2 - u ^ 2) - (log (m + u) - log (m - u))
  have hd : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt r (4 * m * u ^ 2 / (m ^ 2 - u ^ 2) ^ 2) u := fun u hu => by
    have hum : u < m := lt_of_le_of_lt hu.2 htm
    have hplus : 0 < m + u := by linarith [hu.1]
    have hminus : 0 < m - u := by linarith
    have hden : m ^ 2 - u ^ 2 ≠ 0 := by nlinarith
    have hid := hasDerivAt_id' u
    have hnum := hid.const_mul (2 * m)
    have hdenom := (hasDerivAt_const u (m ^ 2)).sub (hid.pow 2)
    have hq := hnum.div hdenom hden
    have hl1 := (hid.const_add m).log hplus.ne'
    have hl2 := ((hasDerivAt_const u m).sub hid).log hminus.ne'
    convert hq.sub (hl1.sub hl2) using 1
    dsimp only [Pi.sub_apply, Pi.pow_apply]
    field_simp [hplus.ne', hminus.ne', hden]
    ring
  have hmono : MonotoneOn r (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    positivity
  have h0 : r 0 = 0 := by simp [r]
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  rwa [h0] at hle

/-- Helper: `q(u) = (log (m + u) - log (m - u)) / u` is monotone on `(0, m)`. -/
private lemma log_diff_div_mono {m : ℝ} (hm : 0 < m) :
    MonotoneOn (fun u => (log (m + u) - log (m - u)) / u) (Set.Ioo 0 m) := by
  let q : ℝ → ℝ := fun u => (log (m + u) - log (m - u)) / u
  have hd : ∀ u ∈ Set.Ioo 0 m,
      HasDerivAt q ((2 * m * u / (m ^ 2 - u ^ 2) - (log (m + u) - log (m - u))) / u ^ 2) u :=
    fun u hu => by
      have hplus : 0 < m + u := by linarith [hu.1]
      have hminus : 0 < m - u := by linarith [hu.2]
      have hden : m ^ 2 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      have hid := hasDerivAt_id' u
      have hl1 := (hid.const_add m).log hplus.ne'
      have hl2 := ((hasDerivAt_const u m).sub hid).log hminus.ne'
      convert (hl1.sub hl2).div hid hu.1.ne' using 1
      dsimp only [Pi.sub_apply]
      field_simp [hplus.ne', hminus.ne', hden, hu.1.ne']
      ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 m)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  have hu' := interior_subset hu
  rw [(hd u hu').deriv]
  exact div_nonneg (ratio_aux_nonneg hm hu'.1.le hu'.2) (sq_nonneg u)

/-- Symmetrized chord bound for the first term of `baselineRow` (Lemma 6.1). -/
lemma sym_chord_bound {p y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (((1 - p) + p * y) * log (1 + (p / (1 - p)) * y) +
      ((1 - p) + p * (1 - y)) * log (1 + (p / (1 - p)) * (1 - y))) / 2 ≤
    -log (1 - p) / 2 - 6 * p * psi p * y * (1 - y) := by
  set f := 1 - p
  have hf : 0 < f := by dsimp only [f]; linarith
  set m := 1 - p / 2
  set a := p / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hm : 0 < m := by dsimp only [m]; linarith
  have ham : a < m := by dsimp only [a, m]; linarith
  set t := |p * (y - 1 / 2)|
  have ht0 : 0 ≤ t := abs_nonneg _
  have hta : t ≤ a := by
    dsimp only [t, a]
    rw [abs_le]
    constructor <;> nlinarith
  let g : ℝ → ℝ := fun u => ((m + u) * log (m + u) + (m - u) * log (m - u)) / 2
  have hg_sym : g (p * (y - 1 / 2)) = g t := by
    dsimp only [g, t]
    rcases le_total 0 (p * (y - 1 / 2)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; ring_nf
  have hlhs_eq :
      ((f + p * y) * log (1 + (p / f) * y) + (f + p * (1 - y)) * log (1 + (p / f) * (1 - y))) / 2 =
      g t - m * log f := by
    rw [← hg_sym]
    have h1 : f + p * y = m + p * (y - 1 / 2) := by dsimp only [f, m]; ring
    have h2 : f + p * (1 - y) = m - p * (y - 1 / 2) := by dsimp only [f, m]; ring
    have h1_pos : 0 < f + p * y := by nlinarith
    have h2_pos : 0 < f + p * (1 - y) := by nlinarith
    have hr1 : 1 + (p / f) * y = (f + p * y) / f := by field_simp [hf.ne']
    have hr2 : 1 + (p / f) * (1 - y) = (f + p * (1 - y)) / f := by field_simp [hf.ne']
    rw [hr1, hr2, Real.log_div h1_pos.ne' hf.ne', Real.log_div h2_pos.ne' hf.ne']
    dsimp only [g]
    rw [← h1, ← h2]
    have hsum : (f + p * y) + (f + p * (1 - y)) = 2 * m := by dsimp only [f, m]; ring
    linarith [congrArg (· * log f) hsum]
  have hga : g a = f * log f / 2 := by
    dsimp only [g, a, m, f]
    have h1 : 1 - p / 2 + p / 2 = 1 := by ring
    have h2 : 1 - p / 2 - p / 2 = 1 - p := by ring
    rw [h1, h2, Real.log_one, mul_zero, zero_add]
  have hg0 : g 0 = m * log m := by
    dsimp only [g]; ring_nf
  have hga_sub : g a - g 0 = (3 / 2) * p * psi p := by
    rw [hga, hg0, psi]
    dsimp only [f, m]
    field_simp [hp0.ne']
  have ht2 : 4 * y * (1 - y) = 1 - t ^ 2 / a ^ 2 := by
    have htsq : t ^ 2 = (p * (y - 1 / 2)) ^ 2 := sq_abs _
    rw [htsq]
    dsimp only [a]
    field_simp [hp0.ne']
    ring
  have hrhs_eq : -log f / 2 - 6 * p * psi p * y * (1 - y) =
      g 0 + (g a - g 0) * (t ^ 2 / a ^ 2) - m * log f := by
    have h1 : 6 * p * psi p * y * (1 - y) = (g a - g 0) * (1 - t ^ 2 / a ^ 2) := by
      rw [hga_sub, ← ht2]; ring
    have h2 : -log f / 2 = g a - m * log f := by
      rw [hga]; dsimp only [f, m]; ring
    linarith
  rw [hlhs_eq, hrhs_eq]
  suffices hquad : g t - g 0 ≤ (g a - g 0) * (t ^ 2 / a ^ 2) by linarith
  rcases ht0.eq_or_lt with ht_eq | ht_pos
  · rw [← ht_eq]; simp
  rcases hta.eq_or_lt with hta_eq | hta_lt
  · rw [hta_eq, div_self (pow_ne_zero 2 ha.ne'), mul_one]
  -- Now `0 < t < a < m`: apply Cauchy MVT on `[0, t]` and `[t, a]`!
  have hg_deriv : ∀ u ∈ Set.Icc 0 a, HasDerivAt g ((log (m + u) - log (m - u)) / 2) u := fun u hu => by
    have hplus : 0 < m + u := by linarith [hu.1]
    have hminus : 0 < m - u := by linarith [hu.2]
    have hid := hasDerivAt_id' u
    have h1 := (hid.const_add m).mul ((hid.const_add m).log hplus.ne')
    have h2 := ((hasDerivAt_const u m).sub hid).mul (((hasDerivAt_const u m).sub hid).log hminus.ne')
    convert (h1.add h2).div_const 2 using 1
    dsimp only [Pi.sub_apply]
    field_simp [hplus.ne', hminus.ne']; ring
  have hsq_deriv : ∀ u : ℝ, HasDerivAt (fun x => x ^ 2) (2 * u) u := fun u => by
    convert (hasDerivAt_id' u).pow 2 using 1; norm_num
  have hcont_g : ContinuousOn g (Set.Icc 0 a) :=
    fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
  have hcont_sq : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc 0 a) :=
    (continuous_pow 2).continuousOn
  obtain ⟨c₁, hc₁, hrat₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun x => x ^ 2)
    (fun x => 2 * x) ht_pos (hcont_sq.mono (Set.Icc_subset_Icc_right hta_lt.le))
    (fun u _ => hsq_deriv u) g (fun u => (log (m + u) - log (m - u)) / 2)
    (hcont_g.mono (Set.Icc_subset_Icc_right hta_lt.le))
    (fun u hu => hg_deriv u ⟨hu.1.le, hu.2.le.trans hta_lt.le⟩)
  obtain ⟨c₂, hc₂, hrat₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun x => x ^ 2)
    (fun x => 2 * x) hta_lt (hcont_sq.mono (Set.Icc_subset_Icc_left ht_pos.le))
    (fun u _ => hsq_deriv u) g (fun u => (log (m + u) - log (m - u)) / 2)
    (hcont_g.mono (Set.Icc_subset_Icc_left ht_pos.le))
    (fun u hu => hg_deriv u ⟨ht_pos.le.trans hu.1.le, hu.2.le⟩)
  have hc₁_mem : c₁ ∈ Set.Ioo 0 m := ⟨hc₁.1, hc₁.2.trans (hta_lt.trans ham)⟩
  have hc₂_mem : c₂ ∈ Set.Ioo 0 m := ⟨ht_pos.trans hc₂.1, hc₂.2.trans ham⟩
  have hq_le := log_diff_div_mono hm hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1).le
  have hc₁_pos : 0 < c₁ := hc₁.1
  have hc₂_pos : 0 < c₂ := ht_pos.trans hc₂.1
  have hdiff_pos : 0 < a ^ 2 - t ^ 2 := by nlinarith
  have hslope₁ : (g t - g 0) / t ^ 2 = ((log (m + c₁) - log (m - c₁)) / c₁) / 4 := by
    rw [div_eq_div_iff (pow_ne_zero 2 ht_pos.ne') (by norm_num : (4 : ℝ) ≠ 0)]
    field_simp [hc₁_pos.ne']
    linarith [hrat₁]
  have hslope₂ : (g a - g t) / (a ^ 2 - t ^ 2) = ((log (m + c₂) - log (m - c₂)) / c₂) / 4 := by
    rw [div_eq_div_iff hdiff_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    field_simp [hc₂_pos.ne']
    linarith [hrat₂]
  have hslopes : (g t - g 0) / t ^ 2 ≤ (g a - g t) / (a ^ 2 - t ^ 2) := by
    rw [hslope₁, hslope₂]; linarith
  have hcross : (g t - g 0) * (a ^ 2 - t ^ 2) ≤ (g a - g t) * t ^ 2 := by
    rwa [div_le_div_iff₀ (pow_pos ht_pos 2) hdiff_pos] at hslopes
  have hscaled : (g t - g 0) * a ^ 2 ≤ (g a - g 0) * t ^ 2 := by nlinarith
  rw [mul_div_assoc', le_div_iff₀ (pow_pos ha 2)]
  exact hscaled

/-- Tangent lower bound to `φ(y) = -log y / (1 - y)` at `y = 1/2`, valid on all `(0, 1]`. -/
lemma neg_log_ge_tangent {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (1 - y) * (2 * log 2 + 4 * (log 2 - 1) * (y - 1 / 2)) ≤ -log y := by
  let h : ℝ → ℝ := fun u => -log u - (1 - u) * (2 * log 2 + 4 * (log 2 - 1) * (u - 1 / 2))
  suffices h0 : 0 ≤ h y by dsimp only [h] at h0; linarith
  have hlt1 : log 2 < 1 := log_two_lt_one
  have hgt_half : (1 : ℝ) / 2 < log 2 := half_lt_log_two
  set ystar := 1 / (4 * (1 - log 2))
  have hden_pos : 0 < 4 * (1 - log 2) := by linarith
  have hy_half_lt : (1 : ℝ) / 2 < ystar := by
    dsimp only [ystar]; rw [div_lt_div_iff₀ (by norm_num) hden_pos]; linarith
  have hystar_lt_one : ystar < 1 := by
    dsimp only [ystar]
    rw [div_lt_one hden_pos]
    linarith [log_two_lt_three_fourths]
  have hd : ∀ u : ℝ, 0 < u →
      HasDerivAt h (-(2 * u - 1) * (4 * (1 - log 2) * u - 1) / u) u := fun u hu => by
    have hid := hasDerivAt_id' u
    have h1 := (hid.log hu.ne').neg
    have h2 := ((hasDerivAt_const u (1 : ℝ)).sub hid).mul
      ((hasDerivAt_const u (2 * log 2)).add
        ((hid.sub_const (1 / 2 : ℝ)).const_mul (4 * (log 2 - 1))))
    convert h1.sub h2 using 1
    dsimp only [Pi.sub_apply, Pi.add_apply]
    field_simp [hu.ne']; ring
  have hh_half : h (1 / 2) = 0 := by
    dsimp only [h]
    rw [one_div, Real.log_inv]
    ring
  have hh_one : h 1 = 0 := by
    dsimp only [h]
    rw [Real.log_one]; ring
  rcases le_total y (1 / 2) with hle | hge
  · have hanti : AntitoneOn h (Set.Ioc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
        (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
        (fun u hu => (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      have hu' : 0 < u ∧ u < 1 / 2 := by simpa [interior_Ioc] using hu
      rw [(hd u hu'.1).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hu'.1.le
      have hfac1 : 2 * u - 1 < 0 := by linarith
      have hfac2 : 4 * (1 - log 2) * u - 1 < 0 := by
        have : 4 * (1 - log 2) * u < 4 * (1 - log 2) * (1 / 2) :=
          mul_lt_mul_of_pos_left hu'.2 hden_pos
        linarith
      nlinarith
    have := hanti ⟨hy0, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    rwa [hh_half] at this
  · rcases le_total y ystar with hle2 | hge2
    · have hmono : MonotoneOn h (Set.Icc (1 / 2) ystar) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) ystar)
          (fun u hu => (hd u (by linarith [hu.1])).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (by linarith [(interior_subset hu).1])).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        have hu' := interior_subset hu
        have hu_pos : 0 < u := by linarith [hu'.1]
        rw [(hd u hu_pos).deriv]
        refine div_nonneg ?_ hu_pos.le
        have hfac1 : 0 ≤ 2 * u - 1 := by linarith [hu'.1]
        have hfac2 : 4 * (1 - log 2) * u - 1 ≤ 0 := by
          have : 4 * (1 - log 2) * u ≤ 4 * (1 - log 2) * ystar :=
            mul_le_mul_of_nonneg_left hu'.2 hden_pos.le
          have hmul : 4 * (1 - log 2) * ystar = 1 := by
            dsimp only [ystar]; field_simp [hden_pos.ne']
          linarith
        nlinarith
      have := hmono ⟨le_rfl, hy_half_lt.le⟩ ⟨hge, hle2⟩ hge
      rwa [hh_half] at this
    · have hanti2 : AntitoneOn h (Set.Icc ystar 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc ystar 1)
          (fun u hu => (hd u (by linarith [hu.1, hy_half_lt])).continuousAt.continuousWithinAt)
          (fun u hu => (hd u (by linarith [(interior_subset hu).1, hy_half_lt])).differentiableAt.differentiableWithinAt) ?_
        intro u hu
        have hu' := interior_subset hu
        have hu_pos : 0 < u := by linarith [hu'.1, hy_half_lt]
        rw [(hd u hu_pos).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ hu_pos.le
        have hfac1 : 0 ≤ 2 * u - 1 := by linarith [hu'.1, hy_half_lt]
        have hfac2 : 0 ≤ 4 * (1 - log 2) * u - 1 := by
          have : 4 * (1 - log 2) * ystar ≤ 4 * (1 - log 2) * u :=
            mul_le_mul_of_nonneg_left hu'.1 hden_pos.le
          have hmul : 4 * (1 - log 2) * ystar = 1 := by
            dsimp only [ystar]; field_simp [hden_pos.ne']
          linarith
        nlinarith
      have := hanti2 ⟨hge2, hy1⟩ ⟨hystar_lt_one.le, le_rfl⟩ hy1
      rwa [hh_one] at this

/-- Concavity chord of `-x log x` on `[s, 1]`. -/
lemma neg_mul_log_chord {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx1 : s ≤ x) (hx2 : x ≤ 1) :
    ((1 - x) / (1 - s)) * (-s * log s) ≤ -x * log x := by
  rcases hx1.eq_or_lt with rfl | hxs
  · rw [div_self (by linarith : 1 - s ≠ 0), one_mul]
  rcases hx2.eq_or_lt with rfl | hx_lt
  · simp
  let h : ℝ → ℝ := fun u => -u * log u - ((1 - u) / (1 - s)) * (-s * log s)
  suffices h0 : 0 ≤ h x by dsimp only [h] at h0; linarith
  have hd : ∀ u ∈ Set.Icc s 1, HasDerivAt h (-log u - 1 + (-s * log s) / (1 - s)) u := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hs0 hu.1
    have hid := hasDerivAt_id' u
    have h1 := (hid.neg).mul (hid.log hu_pos.ne')
    have h2 := (((hasDerivAt_const u (1 : ℝ)).sub hid).div_const (1 - s)).mul_const (-s * log s)
    convert h1.sub h2 using 1
    dsimp only [Pi.neg_apply]
    field_simp [hu_pos.ne', (show 1 - s ≠ 0 by linarith)]; ring
  have hcont : ContinuousOn h (Set.Icc s 1) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hmv₁⟩ := exists_hasDerivAt_eq_slope h _ hxs
    (hcont.mono (Set.Icc_subset_Icc_right hx_lt.le))
    (fun u hu => hd u ⟨hu.1.le, hu.2.le.trans hx_lt.le⟩)
  obtain ⟨c₂, hc₂, hmv₂⟩ := exists_hasDerivAt_eq_slope h _ hx_lt
    (hcont.mono (Set.Icc_subset_Icc_left hxs.le))
    (fun u hu => hd u ⟨hxs.le.trans hu.1.le, hu.2.le⟩)
  have hhs : h s = 0 := by dsimp only [h]; rw [div_self (by linarith : 1 - s ≠ 0)]; ring
  have hh1 : h 1 = 0 := by dsimp only [h]; simp
  rw [hhs, sub_zero] at hmv₁
  rw [hh1, zero_sub] at hmv₂
  have hlog_le : log c₁ ≤ log c₂ := Real.log_le_log (hs0.trans hc₁.1) (hc₁.2.trans hc₂.1).le
  have hslope_le : -h x / (1 - x) ≤ h x / (x - s) := by linarith
  have hxs_pos : 0 < x - s := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  rw [div_le_div_iff₀ h1x_pos hxs_pos] at hslope_le
  nlinarith

/-- Variational supremum `l log z - z + 1 ≤ l log l - l + 1` for `l, z > 0`. -/
lemma sup_l_log_sub {l z : ℝ} (hl : 0 < l) (hz : 0 < z) :
    l * log z - z + 1 ≤ l * log l - l + 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz hl)) hl.le
  rw [Real.log_div hz.ne' hl.ne'] at h
  have hr : l * (z / l - 1) = z - l := by field_simp [hl.ne']
  linarith

end ElementaryCalculus

section BetaCombinatorics

/-- Beta weight `((a + u)! * (m - a + v)!) / (m + u + v + 1)!`. -/
def betaWeight (u v a m : ℕ) : ℝ :=
  (((a + u).factorial * (m - a + v).factorial : ℕ) : ℝ) /
    (((m + u + v + 1).factorial : ℕ) : ℝ)

lemma betaWeight_nonneg (u v a m : ℕ) : 0 ≤ betaWeight u v a m := by
  unfold betaWeight; positivity

/-- Universal Hockey-stick / Beta powerset sum identity. -/
lemma sum_powerset_betaWeight {α : Type*} [DecidableEq α] (T : Finset α) :
    ∀ u v : ℕ, ∑ B ∈ T.powerset, betaWeight u v B.card T.card =
      ((u.factorial * v.factorial : ℕ) : ℝ) / (((u + v + 1).factorial : ℕ) : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    intro u v
    simp [betaWeight]
  | @insert x T hx ih =>
    intro u v
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ T.powerset, betaWeight u v B.card (insert x T).card =
          ∑ B ∈ T.powerset, betaWeight u (v + 1) B.card T.card := by
        refine Finset.sum_congr rfl fun B hB => ?_
        have hle : B.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        rw [Finset.card_insert_of_notMem hx]
        unfold betaWeight
        congr 2
        · congr 2; omega
        · congr 1; omega
      have h2 : ∑ B ∈ T.powerset.image (insert x), betaWeight u v B.card (insert x T).card =
          ∑ B ∈ T.powerset, betaWeight (u + 1) v B.card T.card := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun B hB => ?_
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have hle : B.card ≤ T.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
          rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxB]
          unfold betaWeight
          have h1' : B.card + 1 + u = B.card + (u + 1) := by omega
          have h2' : T.card + 1 - (B.card + 1) + v = T.card - B.card + v := by omega
          have h3' : T.card + 1 + u + v + 1 = T.card + (u + 1) + v + 1 := by omega
          rw [h1', h2', h3']
        · intro A hA B hB hab
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have := congrArg (fun s => Finset.erase s x) hab
          rwa [Finset.erase_insert hxA, Finset.erase_insert hxB] at this
      rw [h1, h2, ih u (v + 1), ih (u + 1) v]
      have hden : ((((u + v + 2).factorial : ℕ) : ℝ)) ≠ 0 := by positivity
      have hden1 : ((((u + v + 1).factorial : ℕ) : ℝ)) ≠ 0 := by positivity
      have hfac1 : ((u + (v + 1) + 1).factorial : ℝ) = ((u + v + 2).factorial : ℝ) := by
        congr 2
      have hfac2 : (((u + 1) + v + 1).factorial : ℝ) = ((u + v + 2).factorial : ℝ) := by
        congr 2; omega
      rw [hfac1, hfac2, ← add_div]
      have hstep : (((u + v + 2).factorial : ℕ) : ℝ) = ((u + v + 2 : ℕ) : ℝ) * (((u + v + 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_succ (u + v + 1)
      have hfv : (((v + 1).factorial : ℕ) : ℝ) = ((v + 1 : ℕ) : ℝ) * ((v.factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_succ v
      have hfu : (((u + 1).factorial : ℕ) : ℝ) = ((u + 1 : ℕ) : ℝ) * ((u.factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_succ u
      rw [div_eq_div_iff hden hden1]
      push_cast [hfv, hfu, hstep]
      ring
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
      exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))

lemma betaWeight_symm {a m : ℕ} (ha : a ≤ m) :
    betaWeight 0 0 (m - a) m = betaWeight 0 0 a m := by
  unfold betaWeight
  have h1 : m - (m - a) = a := by omega
  simp only [add_zero, h1, mul_comm]

/-- Exact count of permutations `ord : Perm (Fin n)` for which the set of elements placed after `i`
    equals a prescribed subset `R ⊆ Finset.univ.erase i`. -/
lemma card_ord_above_eq {n : ℕ} (i : Fin n) (R : Finset (Fin n)) (hi : i ∉ R) :
    (Finset.univ.filter fun ord : Perm (Fin n) => Finset.univ.filter (fun k => ord i < ord k) = R).card =
      R.card.factorial * (n - 1 - R.card).factorial := by
  set a := R.card
  set B := (Finset.univ.erase i) \ R
  have hRsub : R ⊆ Finset.univ.erase i := fun k hk =>
    Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hk), Finset.mem_univ k⟩
  have hn_pos : 0 < n := Fin.pos i
  have ha_le : a ≤ n - 1 := by
    have := Finset.card_le_card hRsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
    exact this
  set m := n - 1 - a
  have hBcard : B.card = m := by
    dsimp only [B, m, a]
    rw [Finset.card_sdiff_of_subset hRsub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hmn : m + 1 + a = n := by omega
  let F := Finset.univ.filter fun ord : Perm (Fin n) =>
    Finset.univ.filter (fun k => ord i < ord k) = R
  have hord_i : ∀ ord ∈ F, (ord i).val = m := fun ord hord => by
    have hReq : Finset.univ.filter (fun k => ord i < ord k) = R := (Finset.mem_filter.mp hord).2
    have hBeq : Finset.univ.filter (fun k => ord k < ord i) = B := by
      ext k
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase, and_true]
      constructor
      · intro hlt
        refine ⟨fun h => lt_irrefl _ (h ▸ hlt), fun hkR => ?_⟩
        rw [← hReq] at hkR
        exact not_lt_of_gt hlt (Finset.mem_filter.mp hkR).2
      · rintro ⟨hki, hkR⟩
        rcases lt_or_gt_of_ne (ord.injective.ne hki) with hlt | hgt
        · exact hlt
        · exfalso; apply hkR; rw [← hReq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
    have hcard_lt : (Finset.univ.filter fun k : Fin n => ord k < ord i).card = (ord i).val := by
      have heq : (Finset.univ.filter fun k : Fin n => ord k < ord i).card =
          (Finset.univ.filter fun y : Fin n => y < ord i).card := by
        refine Finset.card_bij (fun k _ => ord k) ?_ (fun _ _ _ _ h => ord.injective h) ?_
        · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        · intro y hy; exact ⟨ord⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hy).2⟩, by simp⟩
      rw [heq]
      have hcard_fin : (Finset.univ.filter fun y : Fin n => y < ord i).card = (ord i).val := by
        rw [← Finset.card_range (ord i).val]
        refine Finset.card_bij (fun (y : Fin n) _ => y.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
        · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
        · intro v hv
          have hvlt : v < (ord i).val := Finset.mem_range.mp hv
          exact ⟨⟨v, hvlt.trans (ord i).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩, rfl⟩
      exact hcard_fin
    rw [← hcard_lt, hBeq, hBcard]
  -- Construct bijection `↥F ≃ ({k // k ∈ R} ≃ Fin a) × ({k // k ∈ B} ≃ Fin m)`.
  let htoFun : ↥F → ({k // k ∈ R} ≃ Fin a) × ({k // k ∈ B} ≃ Fin m) := fun ord =>
    let him : (ord.1 i).val = m := hord_i ord.1 ord.2
    let hReq : Finset.univ.filter (fun k => ord.1 i < ord.1 k) = R := (Finset.mem_filter.mp ord.2).2
    let fR : {k // k ∈ R} → Fin a := fun k =>
      have hgt : ord.1 i < ord.1 k.1 := by
        have hk : k.1 ∈ Finset.univ.filter (fun j => ord.1 i < ord.1 j) := by rw [hReq]; exact k.2
        exact (Finset.mem_filter.mp hk).2
      ⟨(ord.1 k.1).val - (m + 1), by
        have hlt := (ord.1 k.1).isLt
        have hm_lt : m < (ord.1 k.1).val := by rw [← him]; exact hgt
        omega⟩
    let hfR_inj : Function.Injective fR := fun x y hxy => by
      have hx : ord.1 i < ord.1 x.1 :=
        (Finset.mem_filter.mp (show x.1 ∈ Finset.univ.filter (fun j => ord.1 i < ord.1 j) by rw [hReq]; exact x.2)).2
      have hy : ord.1 i < ord.1 y.1 :=
        (Finset.mem_filter.mp (show y.1 ∈ Finset.univ.filter (fun j => ord.1 i < ord.1 j) by rw [hReq]; exact y.2)).2
      have hval := congrArg Fin.val hxy
      dsimp only [fR] at hval
      have h1 : m < (ord.1 x.1).val := by rw [← him]; exact hx
      have h2 : m < (ord.1 y.1).val := by rw [← him]; exact hy
      exact Subtype.ext (ord.1.injective (Fin.ext (by omega)))
    let eR : {k // k ∈ R} ≃ Fin a := Equiv.ofBijective fR
      ((Fintype.bijective_iff_injective_and_card fR).mpr ⟨hfR_inj, by simp [a]⟩)
    let fB : {k // k ∈ B} → Fin m := fun k =>
      have hlt : ord.1 k.1 < ord.1 i := by
        obtain ⟨hk1, hkR⟩ := Finset.mem_sdiff.mp k.2
        have hki : k.1 ≠ i := (Finset.mem_erase.mp hk1).1
        rcases lt_or_gt_of_ne (ord.1.injective.ne hki) with h | h
        · exact h
        · exfalso; apply hkR; rw [← hReq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      ⟨(ord.1 k.1).val, by rw [← him]; exact hlt⟩
    let hfB_inj : Function.Injective fB := fun x y hxy => by
      have hval := congrArg Fin.val hxy
      dsimp only [fB] at hval
      exact Subtype.ext (ord.1.injective (Fin.ext hval))
    let eB : {k // k ∈ B} ≃ Fin m := Equiv.ofBijective fB
      ((Fintype.bijective_iff_injective_and_card fB).mpr ⟨hfB_inj, by simp [hBcard]⟩)
    (eR, eB)
  let hinvFun : ({k // k ∈ R} ≃ Fin a) × ({k // k ∈ B} ≃ Fin m) → ↥F := fun ⟨eR, eB⟩ =>
    let fn : Fin n → Fin n := fun k =>
      if hR : k ∈ R then ⟨m + 1 + (eR ⟨k, hR⟩).val, by have := (eR ⟨k, hR⟩).isLt; omega⟩
      else if hB : k ∈ B then ⟨(eB ⟨k, hB⟩).val, by have := (eB ⟨k, hB⟩).isLt; omega⟩
      else ⟨m, by omega⟩
    have hfn_inj : Function.Injective fn := fun x y hxy => by
      have hval := congrArg Fin.val hxy
      dsimp only [fn] at hval
      by_cases hRx : x ∈ R <;> by_cases hRy : y ∈ R
      · rw [dite_eq_left hRx, dite_eq_left hRy] at hval
        dsimp only at hval
        have h1 : (eR ⟨x, hRx⟩).val = (eR ⟨y, hRy⟩).val := by omega
        exact congrArg Subtype.val (eR.injective (Fin.ext h1))
      · rw [dite_eq_left hRx, dite_eq_right hRy] at hval
        by_cases hBy : y ∈ B
        · rw [dite_eq_left hBy] at hval; have := (eB ⟨y, hBy⟩).isLt; dsimp only at hval; omega
        · rw [dite_eq_right hBy] at hval; dsimp only at hval; omega
      · rw [dite_eq_right hRx, dite_eq_left hRy] at hval
        by_cases hBx : x ∈ B
        · rw [dite_eq_left hBx] at hval; have := (eB ⟨x, hBx⟩).isLt; dsimp only at hval; omega
        · rw [dite_eq_right hBx] at hval; dsimp only at hval; omega
      · rw [dite_eq_right hRx, dite_eq_right hRy] at hval
        by_cases hBx : x ∈ B <;> by_cases hBy : y ∈ B
        · rw [dite_eq_left hBx, dite_eq_left hBy] at hval
          dsimp only at hval
          exact congrArg Subtype.val (eB.injective (Fin.ext hval))
        · rw [dite_eq_left hBx, dite_eq_right hBy] at hval
          have := (eB ⟨x, hBx⟩).isLt; dsimp only at hval; omega
        · rw [dite_eq_right hBx, dite_eq_left hBy] at hval
          have := (eB ⟨y, hBy⟩).isLt; dsimp only at hval; omega
        · have hx : x = i := by
            by_contra hne; exact hBx (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩, hRx⟩)
          have hy : y = i := by
            by_contra hne; exact hBy (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩, hRy⟩)
          exact hx.trans hy.symm
    let ord : Perm (Fin n) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj)
    have hord_mem : ord ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hordi : (ord i).val = m := by
        change (fn i).val = m; dsimp only [fn]; rw [dite_eq_right hi, dite_eq_right hiB]
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (ord i).val < (ord k).val ↔ k ∈ R
      rw [hordi]
      change m < (fn k).val ↔ k ∈ R
      dsimp only [fn]
      by_cases hR : k ∈ R
      · rw [dite_eq_left hR]; dsimp only; simp only [hR, iff_true]; omega
      · rw [dite_eq_right hR]
        by_cases hB : k ∈ B
        · rw [dite_eq_left hB]; have := (eB ⟨k, hB⟩).isLt; dsimp only; simp only [hR, iff_false]; omega
        · rw [dite_eq_right hB]; dsimp only; simp [hR]
    ⟨ord, hord_mem⟩
  have hbij : ↥F ≃ ({k // k ∈ R} ≃ Fin a) × ({k // k ∈ B} ≃ Fin m) :=
    { toFun := htoFun
      invFun := hinvFun
      left_inv := fun ord => by
        refine Subtype.ext (Equiv.ext fun k => Fin.ext ?_)
        have him := hord_i ord.1 ord.2
        have hReq : Finset.univ.filter (fun j => ord.1 i < ord.1 j) = R := (Finset.mem_filter.mp ord.2).2
        dsimp only [hinvFun, htoFun]
        change (if hR : k ∈ R then (⟨m + 1 + ((ord.1 k).val - (m + 1)), _⟩ : Fin n)
          else if hB : k ∈ B then ⟨(ord.1 k).val, _⟩ else ⟨m, _⟩).val = (ord.1 k).val
        by_cases hR : k ∈ R
        · rw [dite_eq_left hR]; dsimp only
          have hgt : ord.1 i < ord.1 k :=
            (Finset.mem_filter.mp (show k ∈ Finset.univ.filter (fun j => ord.1 i < ord.1 j) by rw [hReq]; exact hR)).2
          have : m < (ord.1 k).val := by rw [← him]; exact hgt
          omega
        · rw [dite_eq_right hR]
          by_cases hB : k ∈ B
          · rw [dite_eq_left hB]
          · rw [dite_eq_right hB]
            have hki : k = i := by
              by_contra hne; exact hB (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩, hR⟩)
            rw [hki, him]
      right_inv := fun ⟨eR, eB⟩ => by
        apply Prod.ext
        · ext ⟨k, hk⟩
          dsimp only [htoFun, hinvFun]
          change (if hR : k ∈ R then (⟨m + 1 + (eR ⟨k, hR⟩).val, _⟩ : Fin n)
            else if hB : k ∈ B then ⟨(eB ⟨k, hB⟩).val, _⟩ else ⟨m, _⟩).val - (m + 1) = (eR ⟨k, hk⟩).val
          rw [dite_eq_left hk]; dsimp only; omega
        · ext ⟨k, hk⟩
          have hkR : k ∉ R := (Finset.mem_sdiff.mp hk).2
          dsimp only [htoFun, hinvFun]
          change (if hR : k ∈ R then (⟨m + 1 + (eR ⟨k, hR⟩).val, _⟩ : Fin n)
            else if hB : k ∈ B then ⟨(eB ⟨k, hB⟩).val, _⟩ else ⟨m, _⟩).val = (eB ⟨k, hk⟩).val
          rw [dite_eq_right hkR, dite_eq_left hk] }
  have hcard_eq : F.card = Fintype.card (({k // k ∈ R} ≃ Fin a) × ({k // k ∈ B} ≃ Fin m)) := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr hbij
  rw [show (Finset.univ.filter fun ord : Perm (Fin n) => Finset.univ.filter (fun k => ord i < ord k) = R) = F from rfl,
    hcard_eq, Fintype.card_prod]
  have hR_eq : Fintype.card ({k // k ∈ R} ≃ Fin a) = a.factorial := by
    let e := Fintype.equivFinOfCardEq (by simp [a] : Fintype.card {k // k ∈ R} = a)
    rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fin a))), Fintype.card_perm, Fintype.card_fin]
  have hB_eq : Fintype.card ({k // k ∈ B} ≃ Fin m) = m.factorial := by
    let e := Fintype.equivFinOfCardEq (by simp [hBcard] : Fintype.card {k // k ∈ B} = m)
    rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl (Fin m))), Fintype.card_perm, Fintype.card_fin]
  rw [hR_eq, hB_eq]

end BetaCombinatorics

section RowEntropyBound

variable {b : ℕ}

/-- Exact finite-subset expansion of `baselineRow M u i` when `0 < moveProb M i < 1`. -/
private lemma baselineRow_exact {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c)
    {u : Fin (b + 2) → ℝ} (hu : ∀ k, 0 < u k)
    {i : Fin (b + 2)} (hp0 : 0 < moveProb M i) :
    let p := moveProb M i
    let f := 1 - p
    let U := Finset.univ.erase i
    let s : Fin (b + 2) → ℝ := fun j => arrowProb M i j / p
    let r := ∑ j ∈ U, M i j * (u j / u i)
    let Q : Fin (b + 2) → ℝ := fun j => M i j * (u j / u i) / r
    let Y : Finset (Fin (b + 2)) → ℝ := fun A => ∑ d ∈ A, s d
    0 < r ∧
    baselineRow M u i =
      p * log r - p * log (p / f) - p * (∑ j ∈ U, s j * log (s j / Q j)) +
      (∑ A ∈ U.powerset, (f + p * Y A) * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card) +
      (∑ A ∈ U.powerset.erase ∅, p * Y A * log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1)) := by
  intro p f U s r Q Y
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hf_pos : 0 < f := one_sub_moveProb_pos hdiag hnn i
  have hp_lt : p < 1 := by dsimp only [f] at hf_pos; linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card (Perm (Fin (b + 2))) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Perm (Fin (b + 2)))
  have hUcard : U.card = b + 1 := by
    dsimp only [U]; rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  -- First show `r > 0` (since `p > 0`, some `σ` with `μ σ > 0` has `σ i ≠ i`, so `M i (σ i) > 0`).
  have hr_pos : 0 < r := by
    have haway : 0 < ∑ σ : Perm (Fin (b + 2)) with σ i ≠ i, Reveal.gibbs (1 + M) σ := by
      rw [Reveal.away_sum hlaw i]; exact hp0
    have hex : ∃ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i ≠ i), 0 < Reveal.gibbs (1 + M) σ := by
      by_contra! h
      have hle : ∑ σ : Perm (Fin (b + 2)) with σ i ≠ i, Reveal.gibbs (1 + M) σ ≤ 0 :=
        Finset.sum_nonpos fun σ hσ => h σ hσ
      linarith
    obtain ⟨σ, hσmem, hσpos⟩ := hex
    have hσne : σ i ≠ i := (Finset.mem_filter.mp hσmem).2
    have hsup := hlaw.supported σ hσpos i
    simp only [Matrix.add_apply, Matrix.one_apply_ne hσne.symm, zero_add] at hsup
    refine lt_of_lt_of_le (mul_pos hsup (div_pos (hu (σ i)) (hu i))) ?_
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hnn i j) (div_pos (hu j) (hu i)).le)
      (Finset.mem_erase.mpr ⟨hσne, Finset.mem_univ _⟩)
  refine ⟨hr_pos, ?_⟩
  let μ := Reveal.gibbs (1 + M)
  let W := Matrix.of fun row col => (1 + M) row col * (u col / u row)
  -- Split `baselineRow` into `firstTerm + secondTerm` using `basePredQ = baseWeight / Z0`.
  have hsplit_term : ∀ ord σ : Perm (Fin (b + 2)),
      μ σ * (log (W i (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) =
      μ σ * (log (W i (σ i)) - log (baseWeight M i (σ i))) +
      μ σ * log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) := fun ord σ => by
    rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
    · have hμ0 : μ σ = 0 := h0.symm; rw [hμ0]; ring
    · have hav := apply_mem_avail_hist ord i σ
      have hZ0 := baseZ_pos_of_gibbs hdiag hnn ord σ hσ i
      have hbw := baseWeight_pos_of_gibbs hdiag hnn hσ i
      have hbq : basePredQ M i (hist ord i σ) (σ i) =
          baseWeight M i (σ i) / ∑ d ∈ avail (hist ord i σ), baseWeight M i d := by
        simp [basePredQ, hav, hZ0]
      rw [hbq, Real.log_div hbw.ne' hZ0.ne']; ring
  have hbase_split : baselineRow M u i =
      (∑ σ : Perm (Fin (b + 2)), μ σ * (log (W i (σ i)) - log (baseWeight M i (σ i)))) +
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ σ : Perm (Fin (b + 2)), μ σ *
          ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) := by
    change (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
      ∑ ord : Perm (Fin (b + 2)), ∑ σ : Perm (Fin (b + 2)),
        μ σ * (log (W i (σ i)) - log (basePredQ M i (hist ord i σ) (σ i))) = _
    simp_rw [hsplit_term, Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul]
    · rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
  -- Evaluate the first term (independent of `ord`).
  have hterm1 : ∑ σ : Perm (Fin (b + 2)), μ σ * (log (W i (σ i)) - log (baseWeight M i (σ i))) =
      p * log r - p * log (p / f) - p * ∑ j ∈ U, s j * log (s j / Q j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin (b + 2)) => σ i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag0 : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = i),
        μ σ * (log (W i (σ i)) - log (baseWeight M i (σ i))) = 0 :=
      Finset.sum_eq_zero fun σ hσ => by
        have hσi : σ i = i := (Finset.mem_filter.mp hσ).2
        have hWi : W i i = 1 := by simp [W, hdiag i, (hu i).ne']
        have hbwi : baseWeight M i i = 1 := by simp [baseWeight]
        rw [hσi, hWi, hbwi, sub_self, mul_zero]
    rw [hdiag0, zero_add]
    have hoff : ∀ j ∈ U,
        (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j),
          μ σ * (log (W i (σ i)) - log (baseWeight M i (σ i)))) =
        p * s j * (log r - log (p / f) - log (s j / Q j)) := fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsum_j : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j), μ σ = p * s j := by
        dsimp only [s]; rw [mul_div_cancel₀ _ hp0.ne']; rfl
      rcases (Finset.sum_nonneg (s := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i = j)
        fun σ _ => hlaw.nonneg σ).eq_or_lt with h0 | hpos
      · have hs0 : s j = 0 := by
          dsimp only [s]; rw [show arrowProb M i j = 0 from h0.symm, zero_div]
        have hzero : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j), μ σ = 0 := fun σ hσ =>
          le_antisymm (by have := Finset.single_le_sum (fun τ _ => hlaw.nonneg τ) hσ; linarith) (hlaw.nonneg σ)
        rw [Finset.sum_eq_zero fun σ hσ => by rw [hzero σ hσ, zero_mul], hs0, mul_zero, zero_mul]
      · have hex : ∃ σ₀ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j), 0 < μ σ₀ := by
          by_contra! h
          have hle := Finset.sum_nonpos (s := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i = j)
            (f := μ) fun σ hσ => h σ hσ
          linarith
        obtain ⟨σ₀, hσ₀mem, hσ₀pos⟩ := hex
        have hσ₀j : σ₀ i = j := (Finset.mem_filter.mp hσ₀mem).2
        have hMij_pos : 0 < M i j := by
          have := hlaw.supported σ₀ hσ₀pos i
          rw [hσ₀j] at this
          simpa [Matrix.add_apply, Matrix.one_apply_ne hji.symm] using this
        have hW_pos : 0 < W i j := by
          dsimp only [W, Matrix.of_apply]
          simp only [Matrix.add_apply, Matrix.one_apply_ne hji.symm, zero_add]
          exact mul_pos hMij_pos (div_pos (hu j) (hu i))
        have hsj_pos : 0 < s j := div_pos hpos hp0
        have hQj_pos : 0 < Q j := div_pos (mul_pos hMij_pos (div_pos (hu j) (hu i))) hr_pos
        have hlog_eq : log (W i j) - log (baseWeight M i j) = log r - log (p / f) - log (s j / Q j) := by
          have hW_eq : W i j = r * Q j := by
            dsimp only [W, Q, Matrix.of_apply]
            simp only [Matrix.add_apply, Matrix.one_apply_ne hji.symm, zero_add]
            field_simp [hr_pos.ne']
          have hbw_eq : baseWeight M i j = (p / f) * s j := by
            dsimp only [baseWeight, s, f, p]; rw [ite_eq_right hji]; field_simp [hp0.ne', hf_pos.ne']
          rw [hW_eq, hbw_eq, Real.log_mul hr_pos.ne' hQj_pos.ne',
            Real.log_mul (div_pos hp0 hf_pos).ne' hsj_pos.ne', Real.log_div hsj_pos.ne' hQj_pos.ne']
          ring
        have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j),
            μ σ * (log (W i (σ i)) - log (baseWeight M i (σ i))) =
            (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j), μ σ) *
              (log r - log (p / f) - log (s j / Q j)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2, hlog_eq]
        rw [hcongr, hsum_j]
    rw [Finset.sum_congr rfl hoff]
    have hsum_s : ∑ j ∈ U, s j = 1 := by
      dsimp only [s, U]; rw [← Finset.sum_div, arrowProb_sum_ne hnn i, div_self hp0.ne']
    have hexp : ∑ j ∈ U, p * s j * (log r - log (p / f) - log (s j / Q j)) =
        (∑ j ∈ U, s j) * (p * log r - p * log (p / f)) - p * ∑ j ∈ U, s j * log (s j / Q j) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, hsum_s, one_mul]
  -- Evaluate the second term by grouping `ord` according to `S = (avail (hist ord i σ)).erase i` and `i ∈ avail`.
  have hZ0_formula : ∀ (ord σ : Perm (Fin (b + 2))),
      ∑ d ∈ avail (hist ord i σ), baseWeight M i d =
      if i ∈ avail (hist ord i σ) then
        1 + (p / f) * Y ((avail (hist ord i σ)).erase i)
      else (p / f) * Y ((avail (hist ord i σ)).erase i) := fun ord σ => by
    have hrest : ∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d =
        (p / f) * Y ((avail (hist ord i σ)).erase i) := by
      dsimp only [Y, s, f, p]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [baseWeight, ite_eq_right (Finset.mem_erase.mp hd).1]
      field_simp [hp0.ne', hf_pos.ne']
    by_cases hi : i ∈ avail (hist ord i σ)
    · rw [ite_eq_left hi, ← Finset.add_sum_erase _ _ hi, hrest]
      rw [show baseWeight M i i = 1 from by simp [baseWeight]]
    · rw [ite_eq_right hi]
      conv_lhs => rw [← Finset.erase_eq_of_notMem hi]
      exact hrest
  -- Helper: convert `((a! * (b+1-a)!) / (b+2)!)` into `betaWeight`.
  have hcard_fac : (Fintype.card (Perm (Fin (b + 2))) : ℝ) = (((b + 2).factorial : ℕ) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  -- For `σ i = i`, evaluate the average over `ord` directly as a sum over `A ∈ U.powerset`.
  have hord_fixed : ∀ σ : Perm (Fin (b + 2)), σ i = i →
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) =
      ∑ A ∈ U.powerset, log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card := fun σ hσi => by
    have hinv_i : σ⁻¹ i = i := by apply σ.injective; simpa using hσi.symm
    have hi_av : ∀ ord : Perm (Fin (b + 2)), i ∈ avail (hist ord i σ) := fun ord => by
      rw [mem_avail_hist_iff, hinv_i]
    have hmaps : ∀ ord ∈ (Finset.univ : Finset (Perm (Fin (b + 2)))),
        (avail (hist ord i σ)).erase i ∈ U.powerset := fun ord _ =>
      Finset.mem_powerset.mpr fun d hd =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, Finset.mem_univ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAU : A ⊆ U := Finset.mem_powerset.mp hA
    have hcongr : ∑ ord ∈ Finset.univ.filter (fun ord : Perm (Fin (b + 2)) => (avail (hist ord i σ)).erase i = A),
        log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) =
        ((Finset.univ.filter (fun ord : Perm (Fin (b + 2)) => (avail (hist ord i σ)).erase i = A)).card : ℝ) *
          log (1 + (p / f) * Y A) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun ord hord => ?_
      rw [hZ0_formula ord σ, ite_eq_left (hi_av ord), (Finset.mem_filter.mp hord).2]
    rw [hcongr]
    -- Count fiber via `card_ord_above_eq` with `R = A.image (fun x => σ⁻¹ x)`.
    let R := A.image (fun x => σ⁻¹ x)
    have hiR : i ∉ R := fun h => by
      obtain ⟨d, hdA, hdeq⟩ := Finset.mem_image.mp h
      have hdi : d ≠ i := (Finset.mem_erase.mp (hAU hdA)).1
      exact hdi (by have := congrArg σ hdeq; simpa [hσi] using this)
    have hRcard : R.card = A.card := Finset.card_image_of_injective A σ⁻¹.injective
    have hfib_eq : (Finset.univ.filter fun ord : Perm (Fin (b + 2)) => (avail (hist ord i σ)).erase i = A) =
        Finset.univ.filter fun ord : Perm (Fin (b + 2)) => Finset.univ.filter (fun k => ord i < ord k) = R := by
      ext ord; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hS; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_image]
        constructor
        · intro hlt
          have hki : k ≠ i := fun h => lt_irrefl _ (h ▸ hlt)
          have hσk_ne : σ k ≠ i := fun h => hki (σ.injective (h.trans hσi.symm))
          refine ⟨σ k, ?_, by simp⟩
          rw [← hS]; exact Finset.mem_erase.mpr ⟨hσk_ne, (mem_avail_hist_iff ord i σ (σ k)).mpr (by simpa using hlt.le)⟩
        · rintro ⟨d, hdA, rfl⟩
          rw [← hS] at hdA
          obtain ⟨hdi, hdav⟩ := Finset.mem_erase.mp hdA
          have hle := (mem_avail_hist_iff ord i σ d).mp hdav
          have hne : σ⁻¹ d ≠ i := fun h => hdi (by have := congrArg σ h; simpa [hσi] using this)
          exact lt_of_le_of_ne hle (ord.injective.ne hne.symm)
      · intro hR; ext d; simp only [Finset.mem_erase, mem_avail_hist_iff]
        constructor
        · rintro ⟨hdi, hle⟩
          have hne : σ⁻¹ d ≠ i := fun h => hdi (by have := congrArg σ h; simpa [hσi] using this)
          have hmem : σ⁻¹ d ∈ R := by rw [← hR]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle (ord.injective.ne hne.symm)⟩
          obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp hmem
          exact σ⁻¹.injective heq ▸ hd'
        · intro hdA
          have hdi : d ≠ i := (Finset.mem_erase.mp (hAU hdA)).1
          have hmem : σ⁻¹ d ∈ Finset.univ.filter (fun k => ord i < ord k) := by
            rw [hR]; exact Finset.mem_image_of_mem (fun x => σ⁻¹ x) hdA
          exact ⟨hdi, (Finset.mem_filter.mp hmem).2.le⟩
    rw [hfib_eq, card_ord_above_eq i R hiR, hRcard, hcard_fac]
    unfold betaWeight
    rw [hUcard]
    have hsub1 : b + 2 - 1 - A.card = b + 1 - A.card := by omega
    have hfac : (((b + 1 + 0 + 0 + 1).factorial : ℕ) : ℝ) = (((b + 2).factorial : ℕ) : ℝ) := by
      congr 2
    rw [hsub1, hfac]
    simp only [add_zero]
    ring
  -- For `σ i = j ≠ i`, evaluate the average over `ord` as a sum over `A ∈ U.powerset` with `j ∈ A`.
  have hord_move : ∀ (σ : Perm (Fin (b + 2))) (j : Fin (b + 2)), σ i = j → j ≠ i →
      (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
        ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) =
      (∑ A ∈ U.powerset, if j ∈ A then log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card else 0) +
      (∑ A ∈ U.powerset.erase ∅, if j ∈ A then log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1) else 0) :=
    fun σ j hσi hji => by
      have hinv_j : σ⁻¹ j = i := by apply σ.injective; simpa using hσi.symm
      have hinv_i_ne : σ⁻¹ i ≠ i := fun h => hji (by have := congrArg σ h; simpa [hσi] using this.symm)
      have hj_av : ∀ ord : Perm (Fin (b + 2)), j ∈ (avail (hist ord i σ)).erase i := fun ord =>
        Finset.mem_erase.mpr ⟨hji, (mem_avail_hist_iff ord i σ j).mpr (by rw [hinv_j])⟩
      have hmaps : ∀ ord ∈ (Finset.univ : Finset (Perm (Fin (b + 2)))),
          (avail (hist ord i σ)).erase i ∈ U.powerset := fun ord _ =>
        Finset.mem_powerset.mpr fun d hd =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, Finset.mem_univ _⟩
      -- Split `∑ ord` into `i ∈ avail` and `i ∉ avail`.
      have hsplit_av : ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) =
          (∑ ord : Perm (Fin (b + 2)), if i ∈ avail (hist ord i σ) then log (1 + (p / f) * Y ((avail (hist ord i σ)).erase i)) else 0) +
          (∑ ord : Perm (Fin (b + 2)), if i ∉ avail (hist ord i σ) then log ((p / f) * Y ((avail (hist ord i σ)).erase i)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ord _ => ?_
        rw [hZ0_formula ord σ]
        by_cases hi : i ∈ avail (hist ord i σ) <;> simp [hi]
      rw [hsplit_av, mul_add]
      congr 1
      · -- Subcase 2a (`i ∈ avail`): fiberwise by `A = (avail (hist ord i σ)).erase i`.
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAU : A ⊆ U := Finset.mem_powerset.mp hA
        by_cases hjA : j ∈ A
        · rw [ite_eq_left hjA]
          have hcongr : ∑ ord ∈ Finset.univ.filter (fun ord : Perm (Fin (b + 2)) => (avail (hist ord i σ)).erase i = A),
              (if i ∈ avail (hist ord i σ) then log (1 + (p / f) * Y ((avail (hist ord i σ)).erase i)) else 0) =
              ((Finset.univ.filter (fun ord : Perm (Fin (b + 2)) =>
                (avail (hist ord i σ)).erase i = A ∧ i ∈ avail (hist ord i σ))).card : ℝ) *
                log (1 + (p / f) * Y A) := by
            rw [← Finset.sum_filter, Finset.filter_filter, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun ord hord => by rw [(Finset.mem_filter.mp hord).2.1]
          rw [hcongr]
          let R := insert (σ⁻¹ i) ((A.erase j).image (fun x => σ⁻¹ x))
          have hiR : i ∉ R := fun h => by
            rcases Finset.mem_insert.mp h with heq | hmem
            · exact hinv_i_ne heq.symm
            · obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hmem
              exact (Finset.mem_erase.mp hd).1 (by have := congrArg σ hdeq; simpa [hσi] using this)
          have hnot_img : σ⁻¹ i ∉ (A.erase j).image (fun x => σ⁻¹ x) := fun h => by
            obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp h
            have hdi : d ≠ i := (Finset.mem_erase.mp (hAU (Finset.mem_erase.mp hd).2)).1
            exact hdi (σ⁻¹.injective hdeq)
          have hRcard : R.card = A.card := by
            dsimp only [R]
            rw [Finset.card_insert_of_notMem hnot_img, Finset.card_image_of_injective _ σ⁻¹.injective,
              Finset.card_erase_of_mem hjA]
            have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hjA⟩
            omega
          have hfib_eq : (Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
              (avail (hist ord i σ)).erase i = A ∧ i ∈ avail (hist ord i σ)) =
              Finset.univ.filter fun ord : Perm (Fin (b + 2)) => Finset.univ.filter (fun k => ord i < ord k) = R := by
            ext ord; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hS, hiav⟩; ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
              constructor
              · intro hlt
                by_cases hk : k = σ⁻¹ i
                · exact Or.inl hk
                · right
                  have hσk_i : σ k ≠ i := fun h => hk (by apply σ.injective; simpa using h)
                  have hki : k ≠ i := fun h => lt_irrefl _ (h ▸ hlt)
                  have hσk_j : σ k ≠ j := fun h => hki (σ.injective (h.trans hσi.symm))
                  refine ⟨σ k, ⟨hσk_j, ?_⟩, by simp⟩
                  rw [← hS]; exact Finset.mem_erase.mpr ⟨hσk_i, (mem_avail_hist_iff ord i σ (σ k)).mpr (by simpa using hlt.le)⟩
              · rintro (rfl | ⟨d, ⟨hdj, hdA⟩, rfl⟩)
                · exact lt_of_le_of_ne ((mem_avail_hist_iff ord i σ i).mp hiav) (ord.injective.ne hinv_i_ne.symm)
                · rw [← hS] at hdA
                  have hle := (mem_avail_hist_iff ord i σ d).mp (Finset.mem_erase.mp hdA).2
                  have hne : σ⁻¹ d ≠ i := fun h => hdj (by have := congrArg σ h; simpa [hσi] using this)
                  exact lt_of_le_of_ne hle (ord.injective.ne hne.symm)
            · intro hR
              have hiav : i ∈ avail (hist ord i σ) := by
                rw [mem_avail_hist_iff]
                have hmem : σ⁻¹ i ∈ Finset.univ.filter (fun k => ord i < ord k) := by
                  rw [hR]; exact Finset.mem_insert_self _ _
                exact (Finset.mem_filter.mp hmem).2.le
              refine ⟨?_, hiav⟩
              ext d; simp only [Finset.mem_erase, mem_avail_hist_iff]
              constructor
              · rintro ⟨hdi, hle⟩
                by_cases hdj : d = j
                · exact hdj ▸ hjA
                · have hne : σ⁻¹ d ≠ i := fun h => hdj (by have := congrArg σ h; simpa [hσi] using this)
                  have hmem : σ⁻¹ d ∈ R := by
                    rw [← hR]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle (ord.injective.ne hne.symm)⟩
                  rcases Finset.mem_insert.mp hmem with heq | himg
                  · exact absurd (σ⁻¹.injective heq) hdi
                  · obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp himg
                    exact (Finset.mem_erase.mp (σ⁻¹.injective heq ▸ hd')).2
              · intro hdA
                have hdi : d ≠ i := (Finset.mem_erase.mp (hAU hdA)).1
                by_cases hdj : d = j
                · rw [hdj, hinv_j]; exact ⟨hji, le_rfl⟩
                · have hmem : σ⁻¹ d ∈ Finset.univ.filter (fun k => ord i < ord k) := by
                    rw [hR]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun x => σ⁻¹ x) (Finset.mem_erase.mpr ⟨hdj, hdA⟩))
                  exact ⟨hdi, (Finset.mem_filter.mp hmem).2.le⟩
          rw [hfib_eq, card_ord_above_eq i R hiR, hRcard, hcard_fac]
          unfold betaWeight
          rw [hUcard]
          have hsub1 : b + 2 - 1 - A.card = b + 1 - A.card := by omega
          have hfac : (((b + 1 + 0 + 0 + 1).factorial : ℕ) : ℝ) = (((b + 2).factorial : ℕ) : ℝ) := by
            congr 2
          rw [hsub1, hfac]; simp only [add_zero]; ring
        · rw [ite_eq_right hjA]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ord hord => ?_)
          have hS := (Finset.mem_filter.mp hord).2
          exact absurd (hS ▸ hj_av ord) hjA
      · -- Subcase 2b (`i ∉ avail`): fiberwise by `A ∈ U.powerset.erase ∅`.
        have hmaps_ne : ∀ ord ∈ (Finset.univ : Finset (Perm (Fin (b + 2)))),
            (avail (hist ord i σ)).erase i ∈ U.powerset.erase ∅ := fun ord _ =>
          Finset.mem_erase.mpr ⟨Finset.ne_empty_of_mem (hj_av ord), hmaps ord (Finset.mem_univ _)⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_ne, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
        by_cases hjA : j ∈ A
        · rw [ite_eq_left hjA]
          have hcongr : ∑ ord ∈ Finset.univ.filter (fun ord : Perm (Fin (b + 2)) => (avail (hist ord i σ)).erase i = A),
              (if i ∉ avail (hist ord i σ) then log ((p / f) * Y ((avail (hist ord i σ)).erase i)) else 0) =
              ((Finset.univ.filter (fun ord : Perm (Fin (b + 2)) =>
                (avail (hist ord i σ)).erase i = A ∧ i ∉ avail (hist ord i σ))).card : ℝ) *
                log ((p / f) * Y A) := by
            rw [← Finset.sum_filter, Finset.filter_filter, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun ord hord => by rw [(Finset.mem_filter.mp hord).2.1]
          rw [hcongr]
          let R := (A.erase j).image (fun x => σ⁻¹ x)
          have hiR : i ∉ R := fun h => by
            obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp h
            exact (Finset.mem_erase.mp hd).1 (by have := congrArg σ hdeq; simpa [hσi] using this)
          have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hjA⟩
          have hRcard : R.card = A.card - 1 := by
            dsimp only [R]; rw [Finset.card_image_of_injective _ σ⁻¹.injective, Finset.card_erase_of_mem hjA]
          have hfib_eq : (Finset.univ.filter fun ord : Perm (Fin (b + 2)) =>
              (avail (hist ord i σ)).erase i = A ∧ i ∉ avail (hist ord i σ)) =
              Finset.univ.filter fun ord : Perm (Fin (b + 2)) => Finset.univ.filter (fun k => ord i < ord k) = R := by
            ext ord; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hS, hinot⟩; ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_image, Finset.mem_erase]
              constructor
              · intro hlt
                have hki : k ≠ i := fun h => lt_irrefl _ (h ▸ hlt)
                have hσk_i : σ k ≠ i := fun h => by
                  have hk_eq : k = σ⁻¹ i := by apply σ.injective; simpa using h
                  rw [hk_eq] at hlt
                  exact hinot ((mem_avail_hist_iff ord i σ i).mpr hlt.le)
                have hσk_j : σ k ≠ j := fun h => hki (σ.injective (h.trans hσi.symm))
                refine ⟨σ k, ⟨hσk_j, ?_⟩, by simp⟩
                rw [← hS]; exact Finset.mem_erase.mpr ⟨hσk_i, (mem_avail_hist_iff ord i σ (σ k)).mpr (by simpa using hlt.le)⟩
              · rintro ⟨d, ⟨hdj, hdA⟩, rfl⟩
                rw [← hS] at hdA
                have hle := (mem_avail_hist_iff ord i σ d).mp (Finset.mem_erase.mp hdA).2
                have hne : σ⁻¹ d ≠ i := fun h => hdj (by have := congrArg σ h; simpa [hσi] using this)
                exact lt_of_le_of_ne hle (ord.injective.ne hne.symm)
            · intro hR
              have hinot : i ∉ avail (hist ord i σ) := fun hiav => by
                have hlt := lt_of_le_of_ne ((mem_avail_hist_iff ord i σ i).mp hiav) (ord.injective.ne hinv_i_ne.symm)
                have hmem : σ⁻¹ i ∈ R := by rw [← hR]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hmem
                exact (Finset.mem_erase.mp (hAU (Finset.mem_erase.mp hd).2)).1 (σ⁻¹.injective heq)
              refine ⟨?_, hinot⟩
              ext d; simp only [Finset.mem_erase, mem_avail_hist_iff]
              constructor
              · rintro ⟨hdi, hle⟩
                by_cases hdj : d = j
                · exact hdj ▸ hjA
                · have hne : σ⁻¹ d ≠ i := fun h => hdj (by have := congrArg σ h; simpa [hσi] using this)
                  have hmem : σ⁻¹ d ∈ R := by
                    rw [← hR]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle (ord.injective.ne hne.symm)⟩
                  obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp hmem
                  exact (Finset.mem_erase.mp (σ⁻¹.injective heq ▸ hd')).2
              · intro hdA
                have hdi : d ≠ i := (Finset.mem_erase.mp (hAU hdA)).1
                by_cases hdj : d = j
                · rw [hdj, hinv_j]; exact ⟨hji, le_rfl⟩
                · have hmem : σ⁻¹ d ∈ Finset.univ.filter (fun k => ord i < ord k) := by
                    rw [hR]; exact Finset.mem_image_of_mem (fun x => σ⁻¹ x) (Finset.mem_erase.mpr ⟨hdj, hdA⟩)
                  exact ⟨hdi, (Finset.mem_filter.mp hmem).2.le⟩
          rw [hfib_eq, card_ord_above_eq i R hiR, hRcard, hcard_fac]
          unfold betaWeight
          rw [hUcard]
          have hAle : A.card ≤ b + 1 := by
            have := Finset.card_le_card hAU; rwa [hUcard] at this
          have hsub1 : b + 2 - 1 - (A.card - 1) = b + 1 - 1 - (A.card - 1) + 1 := by omega
          have hfac : (((b + 1 - 1 + 0 + 1 + 1).factorial : ℕ) : ℝ) = (((b + 2).factorial : ℕ) : ℝ) := by
            congr 2
          rw [hsub1, hfac]; simp only [add_zero]; ring
        · rw [ite_eq_right hjA]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ord hord => ?_)
          have hS := (Finset.mem_filter.mp hord).2
          exact absurd (hS ▸ hj_av ord) hjA
  -- Combine `hord_fixed` and `hord_move` summed over `σ` by partitioning on `σ i`!
  have hterm2 : (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
      ∑ σ : Perm (Fin (b + 2)), μ σ *
        ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d) =
      (∑ A ∈ U.powerset, (f + p * Y A) * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card) +
      (∑ A ∈ U.powerset.erase ∅, p * Y A * log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1)) := by
    rw [Finset.mul_sum]
    have hpull : ∀ σ : Perm (Fin (b + 2)),
        (1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          (μ σ * ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d)) =
        μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d)) :=
      fun σ => by ring
    simp_rw [hpull]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin (b + 2)) => σ i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hfix_sum : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = i),
        μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d)) =
        ∑ A ∈ U.powerset, f * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card := by
      have hc : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = i),
          μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
            ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d)) =
          (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = i), μ σ) *
            ∑ A ∈ U.powerset, log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ hσ => by rw [hord_fixed σ (Finset.mem_filter.mp hσ).2]
      rw [hc]
      have hhome_eq : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = i), μ σ = f := by
        dsimp only [f, p, moveProb, Reveal.home]; ring
      rw [hhome_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    have hmove_sum : ∑ j ∈ U, ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j),
        μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
          ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d)) =
        (∑ A ∈ U.powerset, p * Y A * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card) +
        (∑ A ∈ U.powerset.erase ∅, p * Y A * log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1)) := by
      have hper_j : ∀ j ∈ U,
          (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j),
            μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
              ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d))) =
          (∑ A ∈ U.powerset, if j ∈ A then p * s j * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card else 0) +
          (∑ A ∈ U.powerset.erase ∅, if j ∈ A then p * s j * log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1) else 0) :=
        fun j hj => by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hc : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j),
              μ σ * ((1 / (Fintype.card (Perm (Fin (b + 2))) : ℝ)) *
                ∑ ord : Perm (Fin (b + 2)), log (∑ d ∈ avail (hist ord i σ), baseWeight M i d)) =
              (∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j), μ σ) *
                ((∑ A ∈ U.powerset, if j ∈ A then log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card else 0) +
                 (∑ A ∈ U.powerset.erase ∅, if j ∈ A then log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1) else 0)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun σ hσ => by rw [hord_move σ j (Finset.mem_filter.mp hσ).2 hji]
          rw [hc]
          have hmass : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (b + 2)) => σ i = j), μ σ = p * s j := by
            dsimp only [s]; rw [mul_div_cancel₀ _ hp0.ne']; rfl
          rw [hmass, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
          · exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hper_j, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAU : A ⊆ U := Finset.mem_powerset.mp hA
        have hY : ∑ j ∈ U, (if j ∈ A then p * s j * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card else 0) =
            (∑ j ∈ A, s j) * (p * log (1 + (p / f) * Y A) * betaWeight 0 0 A.card U.card) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hY]; dsimp only [Y]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
        have hY : ∑ j ∈ U, (if j ∈ A then p * s j * log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1) else 0) =
            (∑ j ∈ A, s j) * (p * log ((p / f) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hY]; dsimp only [Y]; ring
    rw [hfix_sum, hmove_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [hbase_split, hterm1, hterm2]
  ring

/-- Lower bound for the row bracket `(1 - ν) ψ(p) + B ≥ ∑_{j ∈ U} s j * Ffn p (s j)`. -/
private lemma row_bracket_ge {α : Type*} [DecidableEq α] (U : Finset α)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s : α → ℝ} (hs_nn : ∀ j ∈ U, 0 ≤ s j) (hs_sum : ∑ j ∈ U, s j = 1) :
    let ν := ∑ j ∈ U, s j ^ 2
    let Y : Finset α → ℝ := fun A => ∑ d ∈ A, s d
    let B := ∑ A ∈ U.powerset.erase ∅, (-Y A * log (Y A)) * betaWeight 0 1 (A.card - 1) (U.card - 1)
    ∑ j ∈ U, s j * Ffn p (s j) ≤ (1 - ν) * psi p + B := by
  intro ν Y B
  have hU_nonempty : U.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs_sum
    norm_num at hs_sum
  have hY_nn : ∀ A ⊆ U, 0 ≤ Y A := fun A hA =>
    Finset.sum_nonneg fun d hd => hs_nn d (hA hd)
  have hY_le : ∀ A ⊆ U, Y A ≤ 1 := fun A hA => by
    rw [← hs_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hA fun d hd _ => hs_nn d hd
  have hY_compl : ∀ A ⊆ U, 1 - Y A = ∑ k ∈ U \ A, s k := fun A hA => by
    have := Finset.sum_sdiff hA (f := s)
    dsimp only [Y]; linarith
  have h1subν : 1 - ν = ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k := by
    have hsq : (1 : ℝ) = (∑ j ∈ U, s j) * (∑ k ∈ U, s k) := by rw [hs_sum, mul_one]
    rw [Finset.sum_mul] at hsq
    have hsplit : ∑ j ∈ U, s j * ∑ k ∈ U, s k =
        (∑ j ∈ U, s j ^ 2) + ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.add_sum_erase _ _ hj, mul_add, Finset.mul_sum, sq]
    dsimp only [ν]; linarith
  -- Check the 2 cases: all `s j ≤ 1 / 2` vs some `s jstar > 1 / 2`.
  by_cases hall : ∀ j ∈ U, s j ≤ 1 / 2
  · -- Case 1: every share `s j ≤ 1/2`.
    have h1subν_ge : (1 : ℝ) / 2 ≤ 1 - ν := by
      have hν_le : ν ≤ 1 / 2 := by
        calc ν = ∑ j ∈ U, s j * s j := Finset.sum_congr rfl fun j _ => sq (s j)
          _ ≤ ∑ j ∈ U, s j * (1 / 2) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hall j hj) (hs_nn j hj)
          _ = 1 / 2 := by rw [← Finset.sum_mul, hs_sum, one_mul]
      linarith
    -- Show `B ≥ (2 * log 2 / 3) * (1 - ν)` using `neg_log_ge_tangent`!
    have hB_ge : (2 * log 2 / 3) * (1 - ν) ≤ B := by
      have hpt : ∀ A ∈ U.powerset.erase ∅,
          (∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2))) ≤
          -Y A * log (Y A) := fun A hA => by
        have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
        have hfact : ∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2)) =
            Y A * (1 - Y A) * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2)) := by
          rw [hY_compl A hAU]
          dsimp only [Y]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfact]
        rcases (hY_nn A hAU).eq_or_lt with h0 | hYpos
        · rw [← h0]; simp
        · have htan := neg_log_ge_tangent hYpos (hY_le A hAU)
          have := mul_le_mul_of_nonneg_left htan hYpos.le
          linarith
      have hB_step1 :
          ∑ A ∈ U.powerset.erase ∅,
            (∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2))) *
              betaWeight 0 1 (A.card - 1) (U.card - 1) ≤ B :=
        Finset.sum_le_sum fun A hA =>
          mul_le_mul_of_nonneg_right (hpt A hA) (betaWeight_nonneg _ _ _ _)
      refine le_trans ?_ hB_step1
      -- Swap sums to `∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * ∑_{T ⊆ U\{j,k}} ...`!
      have hswap :
          ∑ A ∈ U.powerset.erase ∅,
            (∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2))) *
              betaWeight 0 1 (A.card - 1) (U.card - 1) =
          ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k *
            ∑ T ∈ ((U.erase j).erase k).powerset,
              (2 * log 2 + 4 * (log 2 - 1) * (s j + Y T - 1 / 2)) *
                betaWeight 0 2 T.card ((U.erase j).erase k).card := by
        -- Expand indicator over `j ∈ U`, `k ∈ U.erase j`, `A ∈ U.powerset.erase ∅`.
        have hlhs : ∀ A ∈ U.powerset.erase ∅,
            (∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2))) *
              betaWeight 0 1 (A.card - 1) (U.card - 1) =
            ∑ j ∈ U, ∑ k ∈ U.erase j,
              if j ∈ A ∧ k ∉ A then
                s j * s k * ((2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2)) *
                  betaWeight 0 1 (A.card - 1) (U.card - 1))
              else 0 := fun A hA => by
          have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
          rw [Finset.sum_mul]
          have h1 : ∑ j ∈ A, (∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2))) *
              betaWeight 0 1 (A.card - 1) (U.card - 1) =
              ∑ j ∈ U, if j ∈ A then (∑ k ∈ U \ A, s j * s k * (2 * log 2 + 4 * (log 2 - 1) * (Y A - 1 / 2))) *
                betaWeight 0 1 (A.card - 1) (U.card - 1) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU]
          rw [h1]
          refine Finset.sum_congr rfl fun j hj => ?_
          by_cases hjA : j ∈ A
          · rw [ite_eq_left hjA, Finset.sum_mul]
            have hsub : U \ A = (U.erase j).filter (fun k => k ∉ A) := by
              ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨hkU, hkA⟩ => ⟨⟨fun h => hkA (h ▸ hjA), hkU⟩, hkA⟩, fun ⟨⟨_, hkU⟩, hkA⟩ => ⟨hkU, hkA⟩⟩
            rw [hsub, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hkA : k ∉ A <;> simp [hjA, hkA, mul_assoc]
          · rw [ite_eq_right hjA]
            exact (Finset.sum_eq_zero fun k _ => by simp [hjA]).symm
        rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hkU : k ∈ U := (Finset.mem_erase.mp hk).2
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun A _ => A.erase j) ?_ ?_ ?_ ?_
        · intro A hA
          obtain ⟨hA1, hjA, hkA⟩ := Finset.mem_filter.mp hA
          have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA1).2
          exact Finset.mem_powerset.mpr fun d hd =>
            Finset.mem_erase.mpr ⟨fun h => hkA (h ▸ (Finset.mem_erase.mp hd).2),
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, hAU (Finset.mem_erase.mp hd).2⟩⟩
        · intro A₁ hA₁ A₂ hA₂ heq
          have hj1 := (Finset.mem_filter.mp hA₁).2.1
          have hj2 := (Finset.mem_filter.mp hA₂).2.1
          rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
        · intro T hT
          have hTsub := Finset.mem_powerset.mp hT
          have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
          have hkT : k ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
          refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.insert_nonempty j T).ne_empty,
            Finset.mem_powerset.mpr fun d hd => ?_⟩, Finset.mem_insert_self j T, ?_⟩, Finset.erase_insert hjT⟩
          · rcases Finset.mem_insert.mp hd with rfl | hdT
            · exact hj
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub hdT)).2).2
          · intro h; rcases Finset.mem_insert.mp h with hkj' | hkT'
            · exact hkj hkj'
            · exact hkT hkT'
        · intro A hA
          obtain ⟨hA1, hjA, _⟩ := Finset.mem_filter.mp hA
          have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA1).2
          have hYA : Y A = s j + Y (A.erase j) := by
            dsimp only [Y]; rw [← Finset.add_sum_erase _ _ hjA]
          have hcardA : (A.erase j).card = A.card - 1 := Finset.card_erase_of_mem hjA
          have hcardU2 : ((U.erase j).erase k).card = U.card - 2 := by
            rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj]; omega
          have hU2 : 2 ≤ U.card := by
            have hsub : ({j, k} : Finset α) ⊆ U := fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx'; exact hj
              rw [Finset.mem_singleton.mp hx']; exact hkU
            have := Finset.card_le_card hsub; rwa [Finset.card_pair hkj.symm] at this
          have hA_le_U1 : A.card ≤ U.card - 1 := by
            have hkA := (Finset.mem_filter.mp hA).2.2
            have hsub : A ⊆ U.erase k := fun d hd => Finset.mem_erase.mpr ⟨fun h => hkA (h ▸ hd), hAU hd⟩
            have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hkU] at this
          have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hjA⟩
          have hbw : betaWeight 0 1 (A.card - 1) (U.card - 1) =
              betaWeight 0 2 (A.erase j).card ((U.erase j).erase k).card := by
            unfold betaWeight; rw [hcardA, hcardU2]
            have h1' : U.card - 1 - (A.card - 1) + 1 = U.card - 2 - (A.card - 1) + 2 := by omega
            have h2' : U.card - 1 + 0 + 1 + 1 = U.card - 2 + 0 + 2 + 1 := by omega
            rw [h1', h2']
          rw [hYA, hbw]
      rw [hswap]
      -- Compute the inner `T`-sum explicitly via `sum_powerset_betaWeight`!
      have hinner : ∀ j ∈ U, ∀ k ∈ U.erase j,
          ∑ T ∈ ((U.erase j).erase k).powerset,
            (2 * log 2 + 4 * (log 2 - 1) * (s j + Y T - 1 / 2)) *
              betaWeight 0 2 T.card ((U.erase j).erase k).card =
          (2 * log 2 / 3) + (4 * (log 2 - 1) / 3) * ((1 + 3 * s j - s k) / 4 - 1 / 2) := fun j hj k hk => by
        set W := (U.erase j).erase k
        have hWsum : ∑ T ∈ W.powerset, betaWeight 0 2 T.card W.card = 1 / 3 := by
          rw [sum_powerset_betaWeight W 0 2]; norm_num [Nat.factorial]
        have hWY : ∑ T ∈ W.powerset, Y T * betaWeight 0 2 T.card W.card = (1 / 12) * (1 - s j - s k) := by
          have h1 : ∑ T ∈ W.powerset, Y T * betaWeight 0 2 T.card W.card =
              ∑ l ∈ W, s l * ∑ T ∈ (W.erase l).powerset, betaWeight 1 2 T.card (W.erase l).card := by
            have hsplit : ∀ T ∈ W.powerset, Y T * betaWeight 0 2 T.card W.card =
                ∑ l ∈ W, if l ∈ T then s l * betaWeight 0 2 T.card W.card else 0 := fun T hT => by
              dsimp only [Y]; rw [Finset.sum_mul, ← Finset.sum_filter,
                Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
            rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l hl => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_bij (fun T _ => T.erase l) ?_ ?_ ?_ ?_
            · intro T hT
              obtain ⟨hTW, hlT⟩ := Finset.mem_filter.mp hT
              exact Finset.mem_powerset.mpr fun d hd =>
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
                  Finset.mem_powerset.mp hTW (Finset.mem_erase.mp hd).2⟩
            · intro T₁ hT₁ T₂ hT₂ heq
              rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
                ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
            · intro S hS
              have hSW := Finset.mem_powerset.mp hS
              have hlS : l ∉ S := fun h => (Finset.mem_erase.mp (hSW h)).1 rfl
              refine ⟨insert l S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun d hd => ?_,
                Finset.mem_insert_self l S⟩, Finset.erase_insert hlS⟩
              rcases Finset.mem_insert.mp hd with rfl | hdS
              · exact hl
              · exact (Finset.mem_erase.mp (hSW hdS)).2
            · intro T hT
              obtain ⟨hTW, hlT⟩ := Finset.mem_filter.mp hT
              have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨l, hlT⟩
              have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨l, hl⟩
              have hTle : T.card ≤ W.card := Finset.card_le_card (Finset.mem_powerset.mp hTW)
              have hbw : betaWeight 0 2 T.card W.card = betaWeight 1 2 (T.erase l).card (W.erase l).card := by
                unfold betaWeight
                rw [Finset.card_erase_of_mem hlT, Finset.card_erase_of_mem hl]
                congr 2
                · congr 2 <;> omega
                · congr 1; omega
              rw [hbw]
          rw [h1]
          have h12 : ∀ l ∈ W, ∑ T ∈ (W.erase l).powerset, betaWeight 1 2 T.card (W.erase l).card = 1 / 12 := fun l _ => by
            rw [sum_powerset_betaWeight (W.erase l) 1 2]; norm_num [Nat.factorial]
          rw [Finset.sum_congr rfl fun l hl => by rw [h12 l hl], ← Finset.sum_mul]
          have hsumW : ∑ l ∈ W, s l = 1 - s j - s k := by
            have h1' := Finset.add_sum_erase U s hj
            have h2' := Finset.add_sum_erase (U.erase j) s hk
            dsimp only [W]; linarith
          rw [hsumW]; ring
        have hexp : ∑ T ∈ W.powerset,
            (2 * log 2 + 4 * (log 2 - 1) * (s j + Y T - 1 / 2)) * betaWeight 0 2 T.card W.card =
            (2 * log 2 + 4 * (log 2 - 1) * (s j - 1 / 2)) * (∑ T ∈ W.powerset, betaWeight 0 2 T.card W.card) +
            4 * (log 2 - 1) * (∑ T ∈ W.powerset, Y T * betaWeight 0 2 T.card W.card) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun T _ => by ring
        rw [hexp, hWsum, hWY]; ring
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => by rw [hinner j hj k hk]]
      -- Average `(j, k)` with `(k, j)`!
      have hsym_sum :
          ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k *
            ((2 * log 2 / 3) + (4 * (log 2 - 1) / 3) * ((1 + 3 * s j - s k) / 4 - 1 / 2)) =
          ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k *
            ((2 * log 2 / 3) + (4 * (log 2 - 1) / 3) * ((1 + s j + s k) / 4 - 1 / 2)) := by
        have hswap_jk :
            ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (3 * s j - s k) =
            ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (3 * s k - s j) := by
          have hfilt : ∀ f : α → α → ℝ,
              ∑ j ∈ U, ∑ k ∈ U.erase j, f j k = ∑ j ∈ U, ∑ k ∈ U, if k ≠ j then f j k else 0 := fun f =>
            Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_filter]; congr 1; ext k; simp [Finset.mem_erase, and_comm]
          rw [hfilt, hfilt, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          by_cases h : k = j
          · simp [h]
          · rw [ite_eq_left h, ite_eq_left (Ne.symm h)]; ring
        have hlin : ∀ a1 a2 : α → α → ℝ,
            (∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (2 * log 2 / 3 + (4 * (log 2 - 1) / 3) * ((1 + a1 j k) / 4 - 1 / 2))) -
            (∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (2 * log 2 / 3 + (4 * (log 2 - 1) / 3) * ((1 + a2 j k) / 4 - 1 / 2))) =
            ((log 2 - 1) / 3) * ((∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * a1 j k) -
              (∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * a2 j k)) := fun a1 a2 => by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hdiff := hlin (fun j k => 3 * s j - s k) (fun j k => s j + s k)
        have hmid : ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (3 * s j - s k) =
            ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (s j + s k) := by
          have hadd : (∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (3 * s j - s k)) +
              (∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (3 * s k - s j)) =
              2 * ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k * (s j + s k) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          linarith
        rw [hmid, sub_self, mul_zero] at hdiff
        have heq := sub_eq_zero.mp hdiff
        simpa only [add_sub_assoc, add_assoc] using heq
      rw [hsym_sum, h1subν, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkU : k ∈ U := (Finset.mem_erase.mp hk).2
      have hmean : (1 + s j + s k) / 4 - 1 / 2 ≤ 0 := by linarith [hall j hj, hall k hkU]
      have hneg : 4 * (log 2 - 1) / 3 ≤ 0 := by linarith [log_two_lt_one]
      have hterm : 0 ≤ (4 * (log 2 - 1) / 3) * ((1 + s j + s k) / 4 - 1 / 2) :=
        mul_nonneg_of_nonpos_of_nonpos hneg hmean
      have hss : 0 ≤ s j * s k := mul_nonneg (hs_nn j hj) (hs_nn k hkU)
      nlinarith
    have hlhs_eq : ∑ j ∈ U, s j * Ffn p (s j) = cFn p := by
      calc ∑ j ∈ U, s j * Ffn p (s j)
          = ∑ j ∈ U, s j * cFn p := Finset.sum_congr rfl fun j hj => by rw [Ffn, ite_eq_left (hall j hj)]
        _ = cFn p := by rw [← Finset.sum_mul, hs_sum, one_mul]
    rw [hlhs_eq, cFn]
    have hpsi_nn : 0 ≤ psi p := psi_nonneg hp0 hp1
    have hlog2_pos : 0 < log 2 := by linarith [half_lt_log_two]
    nlinarith
  · -- Case 2: some `jstar ∈ U` has `s jstar > 1 / 2`.
    push Not at hall
    obtain ⟨jstar, hjstar_mem, hgt⟩ := hall
    set sj := s jstar
    have hsj_le : sj ≤ 1 := by
      dsimp only [sj]; rw [← hs_sum]; exact Finset.single_le_sum (fun j hj => hs_nn j hj) hjstar_mem
    have hother_le : ∀ j ∈ U.erase jstar, s j ≤ 1 / 2 := fun j hj => by
      have hsum2 : s j + sj ≤ 1 := by
        rw [← hs_sum, ← Finset.add_sum_erase U s hjstar_mem]
        linarith [Finset.single_le_sum (fun k hk => hs_nn k (Finset.mem_erase.mp hk).2) hj]
      linarith
    have hrest_sum : ∑ j ∈ U.erase jstar, s j = 1 - sj := by
      have := Finset.add_sum_erase U s hjstar_mem
      dsimp only [sj]; linarith
    -- LHS simplifies to `binH sj / 3 + 2 * sj * (1 - sj) * psi p`.
    have hlhs_eq : ∑ j ∈ U, s j * Ffn p (s j) = binH sj / 3 + 2 * sj * (1 - sj) * psi p := by
      rw [← Finset.add_sum_erase _ _ hjstar_mem]
      have h1 : sj * Ffn p sj = binH sj / 3 + 2 * sj * (1 - sj) * psi p - (1 - sj) * cFn p := by
        rw [Ffn, ite_eq_right (not_le.mpr hgt)]
        have hsj_pos : 0 < sj := by linarith
        field_simp [hsj_pos.ne']
      have h2 : ∑ j ∈ U.erase jstar, s j * Ffn p (s j) = (1 - sj) * cFn p := by
        calc ∑ j ∈ U.erase jstar, s j * Ffn p (s j)
            = ∑ j ∈ U.erase jstar, s j * cFn p :=
              Finset.sum_congr rfl fun j hj => by rw [Ffn, ite_eq_left (hother_le j hj)]
          _ = (1 - sj) * cFn p := by rw [← Finset.sum_mul, hrest_sum]
      change sj * Ffn p sj + _ = _; rw [h1, h2]; ring
    rw [hlhs_eq]
    -- Show `1 - ν ≥ 2 * sj * (1 - sj)`.
    have h1subν_ge : 2 * sj * (1 - sj) ≤ 1 - ν := by
      have hrest_sq : ∑ j ∈ U.erase jstar, s j ^ 2 ≤ (1 - sj) ^ 2 := by
        have hsq : (1 - sj) ^ 2 = (∑ j ∈ U.erase jstar, s j) * (∑ k ∈ U.erase jstar, s k) := by
          rw [hrest_sum, sq]
        rw [hsq, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k hk => hs_nn k (Finset.mem_erase.mp hk).2) hj)
          (hs_nn j (Finset.mem_erase.mp hj).2)
      have hν_eq : ν = sj ^ 2 + ∑ j ∈ U.erase jstar, s j ^ 2 := by
        dsimp only [ν, sj]; rw [← Finset.add_sum_erase _ _ hjstar_mem]
      nlinarith
    -- Show `B ≥ binH sj / 3`.
    have hB_ge : binH sj / 3 ≤ B := by
      rcases hsj_le.eq_or_lt with hsj1 | hsj_lt
      · have hH0 : binH sj = 0 := by rw [binH, hsj1]; simp
        rw [hH0, zero_div]
        refine Finset.sum_nonneg fun A hA => ?_
        have hAU : A ⊆ U := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
        refine mul_nonneg ?_ (betaWeight_nonneg _ _ _ _)
        rcases (hY_nn A hAU).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have := Real.log_nonpos hpos.le (hY_le A hAU)
          nlinarith
      · -- `1/2 < sj < 1`: split `A ∈ U.powerset.erase ∅` into `jstar ∈ A` and `jstar ∉ A`!
        set W := U.erase jstar
        have hWcard : W.card = U.card - 1 := Finset.card_erase_of_mem hjstar_mem
        have hB_split : B =
            (∑ T ∈ W.powerset, (-((sj + Y T) * log (sj + Y T))) * betaWeight 0 1 T.card W.card) +
            (∑ T ∈ W.powerset.erase ∅, (-Y T * log (Y T)) * betaWeight 0 1 (T.card - 1) W.card) := by
          have hpart : U.powerset.erase ∅ =
              (W.powerset.image (insert jstar)) ∪ (W.powerset.erase ∅) := by
            ext A
            simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hAne, hAU⟩
              by_cases hjA : jstar ∈ A
              · left
                refine ⟨A.erase jstar, fun d hd => Finset.mem_erase.mpr
                  ⟨(Finset.mem_erase.mp hd).1, hAU (Finset.mem_erase.mp hd).2⟩, Finset.insert_erase hjA⟩
              · right
                exact ⟨hAne, fun d hd => Finset.mem_erase.mpr ⟨fun h => hjA (h ▸ hd), hAU hd⟩⟩
            · rintro (⟨T, hTW, rfl⟩ | ⟨hAne, hAW⟩)
              · refine ⟨(Finset.insert_nonempty jstar T).ne_empty, fun d hd => ?_⟩
                rcases Finset.mem_insert.mp hd with rfl | hdT
                · exact hjstar_mem
                · exact (Finset.mem_erase.mp (hTW hdT)).2
              · exact ⟨hAne, fun d hd => (Finset.mem_erase.mp (hAW hd)).2⟩
          have hdisj : Disjoint (W.powerset.image (insert jstar)) (W.powerset.erase ∅) := by
            rw [Finset.disjoint_left]
            intro A hA1 hA2
            obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hA1
            have hAW := Finset.mem_powerset.mp (Finset.mem_erase.mp hA2).2
            exact (Finset.mem_erase.mp (hAW (Finset.mem_insert_self jstar T))).1 rfl
          dsimp only [B]
          rw [hpart, Finset.sum_union hdisj]
          congr 1
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun T hT => ?_
              have hjT : jstar ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
              have hYins : Y (insert jstar T) = sj + Y T := by
                dsimp only [Y, sj]; rw [Finset.sum_insert hjT]
              rw [hYins, Finset.card_insert_of_notMem hjT, Nat.add_sub_cancel, hWcard]; ring
            · intro T₁ hT₁ T₂ hT₂ heq
              have hj1 : jstar ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
              have hj2 : jstar ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
              have := congrArg (fun s => Finset.erase s jstar) heq
              rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at this
          · exact Finset.sum_congr rfl fun T _ => by rw [hWcard]
        rw [hB_split]
        -- Bound 1 (`jstar ∈ A`): use `neg_mul_log_chord` on `sj + Y T ∈ [sj, 1]`.
        have hpart1 : (-sj * log sj) / 3 ≤
            ∑ T ∈ W.powerset, (-((sj + Y T) * log (sj + Y T))) * betaWeight 0 1 T.card W.card := by
          have hpt : ∀ T ∈ W.powerset,
              ((1 - (sj + Y T)) / (1 - sj)) * (-sj * log sj) * betaWeight 0 1 T.card W.card ≤
              (-((sj + Y T) * log (sj + Y T))) * betaWeight 0 1 T.card W.card := fun T hT => by
            have hTW := Finset.mem_powerset.mp hT
            have hYT_nn : 0 ≤ Y T := Finset.sum_nonneg fun d hd => hs_nn d (Finset.mem_erase.mp (hTW hd)).2
            have hYT_le : Y T ≤ 1 - sj := by
              rw [← hrest_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg hTW fun d hd _ => hs_nn d (Finset.mem_erase.mp hd).2
            have hc := neg_mul_log_chord (x := sj + Y T) (by linarith : 0 < sj) hsj_lt
              (by linarith) (by linarith)
            have hneg : -((sj + Y T) * log (sj + Y T)) = -(sj + Y T) * log (sj + Y T) := by ring
            rw [hneg]
            exact mul_le_mul_of_nonneg_right hc (betaWeight_nonneg _ _ _ _)
          refine le_trans ?_ (Finset.sum_le_sum hpt)
          have hW01 : ∑ T ∈ W.powerset, betaWeight 0 1 T.card W.card = 1 / 2 := by
            rw [sum_powerset_betaWeight W 0 1]; norm_num [Nat.factorial]
          have hWY01 : ∑ T ∈ W.powerset, Y T * betaWeight 0 1 T.card W.card = (1 / 6) * (1 - sj) := by
            have h1 : ∑ T ∈ W.powerset, Y T * betaWeight 0 1 T.card W.card =
                ∑ l ∈ W, s l * ∑ T ∈ (W.erase l).powerset, betaWeight 1 1 T.card (W.erase l).card := by
              have hsp : ∀ T ∈ W.powerset, Y T * betaWeight 0 1 T.card W.card =
                  ∑ l ∈ W, if l ∈ T then s l * betaWeight 0 1 T.card W.card else 0 := fun T hT => by
                dsimp only [Y]; rw [Finset.sum_mul, ← Finset.sum_filter,
                  Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT)]
              rw [Finset.sum_congr rfl hsp, Finset.sum_comm]
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [← Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_bij (fun T _ => T.erase l) ?_ ?_ ?_ ?_
              · intro T hT
                obtain ⟨hTW, hlT⟩ := Finset.mem_filter.mp hT
                exact Finset.mem_powerset.mpr fun d hd =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
                    Finset.mem_powerset.mp hTW (Finset.mem_erase.mp hd).2⟩
              · intro T₁ hT₁ T₂ hT₂ heq
                rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
                  ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
              · intro S hS
                have hSW := Finset.mem_powerset.mp hS
                have hlS : l ∉ S := fun h => (Finset.mem_erase.mp (hSW h)).1 rfl
                refine ⟨insert l S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun d hd => ?_,
                  Finset.mem_insert_self l S⟩, Finset.erase_insert hlS⟩
                rcases Finset.mem_insert.mp hd with rfl | hdS
                · exact hl
                · exact (Finset.mem_erase.mp (hSW hdS)).2
              · intro T hT
                obtain ⟨hTW, hlT⟩ := Finset.mem_filter.mp hT
                have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨l, hlT⟩
                have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨l, hl⟩
                have hTle : T.card ≤ W.card := Finset.card_le_card (Finset.mem_powerset.mp hTW)
                have hbw : betaWeight 0 1 T.card W.card = betaWeight 1 1 (T.erase l).card (W.erase l).card := by
                  unfold betaWeight
                  rw [Finset.card_erase_of_mem hlT, Finset.card_erase_of_mem hl]
                  congr 2
                  · congr 2 <;> omega
                  · congr 1; omega
                rw [hbw]
            rw [h1]
            have h6 : ∀ l ∈ W, ∑ T ∈ (W.erase l).powerset, betaWeight 1 1 T.card (W.erase l).card = 1 / 6 := fun l _ => by
              rw [sum_powerset_betaWeight (W.erase l) 1 1]; norm_num [Nat.factorial]
            rw [Finset.sum_congr rfl fun l hl => by rw [h6 l hl], ← Finset.sum_mul, hrest_sum]; ring
          have hexp : ∑ T ∈ W.powerset,
              ((1 - (sj + Y T)) / (1 - sj)) * (-sj * log sj) * betaWeight 0 1 T.card W.card =
              (-sj * log sj) * ((∑ T ∈ W.powerset, betaWeight 0 1 T.card W.card) -
                (1 / (1 - sj)) * (∑ T ∈ W.powerset, Y T * betaWeight 0 1 T.card W.card)) := by
            rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun T _ => ?_
            have hne : 1 - sj ≠ 0 := by linarith
            field_simp [hne]; ring
          rw [hexp, hW01, hWY01]
          have hne : 1 - sj ≠ 0 := by linarith
          exact le_of_eq (by field_simp [hne]; ring)
        -- Bound 2 (`jstar ∉ A`): use `-Y T * log (Y T) ≥ -Y T * log (1 - sj)`!
        have hpart2 : (-(1 - sj) * log (1 - sj)) / 3 ≤
            ∑ T ∈ W.powerset.erase ∅, (-Y T * log (Y T)) * betaWeight 0 1 (T.card - 1) W.card := by
          have hpt : ∀ T ∈ W.powerset.erase ∅,
              Y T * (-log (1 - sj)) * betaWeight 0 1 (T.card - 1) W.card ≤
              (-Y T * log (Y T)) * betaWeight 0 1 (T.card - 1) W.card := fun T hT => by
            have hTW := Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2
            have hYT_nn : 0 ≤ Y T := Finset.sum_nonneg fun d hd => hs_nn d (Finset.mem_erase.mp (hTW hd)).2
            have hYT_le : Y T ≤ 1 - sj := by
              rw [← hrest_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg hTW fun d hd _ => hs_nn d (Finset.mem_erase.mp hd).2
            refine mul_le_mul_of_nonneg_right ?_ (betaWeight_nonneg _ _ _ _)
            rcases hYT_nn.eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · have hlog := Real.log_le_log hpos hYT_le
              nlinarith
          refine le_trans ?_ (Finset.sum_le_sum hpt)
          have hWY2 : ∑ T ∈ W.powerset.erase ∅, Y T * betaWeight 0 1 (T.card - 1) W.card = (1 / 3) * (1 - sj) := by
            have h1 : ∑ T ∈ W.powerset.erase ∅, Y T * betaWeight 0 1 (T.card - 1) W.card =
                ∑ l ∈ W, s l * ∑ S ∈ (W.erase l).powerset, betaWeight 0 2 S.card (W.erase l).card := by
              have hsp : ∀ T ∈ W.powerset.erase ∅, Y T * betaWeight 0 1 (T.card - 1) W.card =
                  ∑ l ∈ W, if l ∈ T then s l * betaWeight 0 1 (T.card - 1) W.card else 0 := fun T hT => by
                dsimp only [Y]; rw [Finset.sum_mul, ← Finset.sum_filter,
                  Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2)]
              rw [Finset.sum_congr rfl hsp, Finset.sum_comm]
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [← Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_bij (fun T _ => T.erase l) ?_ ?_ ?_ ?_
              · intro T hT
                obtain ⟨hTW, hlT⟩ := Finset.mem_filter.mp hT
                exact Finset.mem_powerset.mpr fun d hd =>
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
                    Finset.mem_powerset.mp (Finset.mem_erase.mp hTW).2 (Finset.mem_erase.mp hd).2⟩
              · intro T₁ hT₁ T₂ hT₂ heq
                rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
                  ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
              · intro S hS
                have hSW := Finset.mem_powerset.mp hS
                have hlS : l ∉ S := fun h => (Finset.mem_erase.mp (hSW h)).1 rfl
                refine ⟨insert l S, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                  ⟨(Finset.insert_nonempty l S).ne_empty, Finset.mem_powerset.mpr fun d hd => ?_⟩,
                  Finset.mem_insert_self l S⟩, Finset.erase_insert hlS⟩
                rcases Finset.mem_insert.mp hd with rfl | hdS
                · exact hl
                · exact (Finset.mem_erase.mp (hSW hdS)).2
              · intro T hT
                obtain ⟨hTW, hlT⟩ := Finset.mem_filter.mp hT
                have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨l, hlT⟩
                have hWpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨l, hl⟩
                have hTle : T.card ≤ W.card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp hTW).2)
                have hbw : betaWeight 0 1 (T.card - 1) W.card = betaWeight 0 2 (T.erase l).card (W.erase l).card := by
                  unfold betaWeight
                  rw [Finset.card_erase_of_mem hlT, Finset.card_erase_of_mem hl]
                  congr 2
                  · congr 2; omega
                  · congr 1; omega
                rw [hbw]
            rw [h1]
            have h3 : ∀ l ∈ W, ∑ S ∈ (W.erase l).powerset, betaWeight 0 2 S.card (W.erase l).card = 1 / 3 := fun l _ => by
              rw [sum_powerset_betaWeight (W.erase l) 0 2]; norm_num [Nat.factorial]
            rw [Finset.sum_congr rfl fun l hl => by rw [h3 l hl], ← Finset.sum_mul, hrest_sum]; ring
          have hexp : ∑ T ∈ W.powerset.erase ∅, Y T * (-log (1 - sj)) * betaWeight 0 1 (T.card - 1) W.card =
              (-log (1 - sj)) * ∑ T ∈ W.powerset.erase ∅, Y T * betaWeight 0 1 (T.card - 1) W.card := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
          rw [hexp, hWY2]; exact le_of_eq (by ring)
        rw [binH]; linarith
    have hpsi_nn : 0 ≤ psi p := psi_nonneg hp0 hp1
    nlinarith

/-- Complete row upper bound (Eq. (r5) + `F` lower bound) for any active row `0 < moveProb M i`. -/
lemma baselineRow_le {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c)
    {u : Fin (b + 2) → ℝ} (hu : ∀ k, 0 < u k)
    {i : Fin (b + 2)} (hp0 : 0 < moveProb M i) :
    let p := moveProb M i
    let U := Finset.univ.erase i
    let s : Fin (b + 2) → ℝ := fun j => arrowProb M i j / p
    let r := ∑ j ∈ U, M i j * (u j / u i)
    let Q : Fin (b + 2) → ℝ := fun j => M i j * (u j / u i) / r
    0 < r ∧
    baselineRow M u i ≤
      p * log r + binH p / 2 - p * (∑ j ∈ U, s j * Ffn p (s j)) -
      p * (∑ j ∈ U, s j * log (s j / Q j)) := by
  intro p U s r Q
  obtain ⟨hr_pos, hexact⟩ := baselineRow_exact hdiag hnn hu hp0
  refine ⟨hr_pos, ?_⟩
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hf_pos : 0 < 1 - p := one_sub_moveProb_pos hdiag hnn i
  have hp1 : p < 1 := by linarith
  have hs_nn : ∀ j ∈ U, 0 ≤ s j := fun j _ =>
    div_nonneg (Finset.sum_nonneg fun σ _ => hlaw.nonneg σ) hp0.le
  have hs_sum : ∑ j ∈ U, s j = 1 := by
    dsimp only [s, U]; rw [← Finset.sum_div, arrowProb_sum_ne hnn i, div_self hp0.ne']
  set Y : Finset (Fin (b + 2)) → ℝ := fun A => ∑ d ∈ A, s d
  set ν := ∑ j ∈ U, s j ^ 2
  have hY_nn : ∀ A ⊆ U, 0 ≤ Y A := fun A hA => Finset.sum_nonneg fun d hd => hs_nn d (hA hd)
  have hY_le : ∀ A ⊆ U, Y A ≤ 1 := fun A hA => by
    rw [← hs_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hA fun d hd _ => hs_nn d hd
  have hY_compl : ∀ A ⊆ U, Y (U \ A) = 1 - Y A := fun A hA => by
    have := Finset.sum_sdiff hA (f := s); dsimp only [Y]; linarith
  -- Bound the first powerset sum by symmetrizing `A ↔ U \ A` and applying `sym_chord_bound`.
  have hT1 : ∑ A ∈ U.powerset, ((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) * betaWeight 0 0 A.card U.card ≤
      -log (1 - p) / 2 - p * (1 - ν) * psi p := by
    have hsym_sum :
        ∑ A ∈ U.powerset, ((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) * betaWeight 0 0 A.card U.card =
        ∑ A ∈ U.powerset, ((1 - p) + p * (1 - Y A)) * log (1 + (p / (1 - p)) * (1 - Y A)) * betaWeight 0 0 A.card U.card := by
      refine Finset.sum_bij (fun A _ => U \ A) ?_ ?_ ?_ ?_
      · intro A _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro A₁ hA₁ A₂ hA₂ heq
        have h1 := Finset.mem_powerset.mp hA₁
        have h2 := Finset.mem_powerset.mp hA₂
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro B hB
        have hBU := Finset.mem_powerset.mp hB
        exact ⟨U \ B, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hBU⟩
      · intro A hA
        have hAU := Finset.mem_powerset.mp hA
        rw [hY_compl A hAU, sub_sub_cancel, Finset.card_sdiff_of_subset hAU, betaWeight_symm (Finset.card_le_card hAU)]
    have havg :
        ∑ A ∈ U.powerset, ((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) * betaWeight 0 0 A.card U.card =
        ∑ A ∈ U.powerset,
          ((((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) +
            ((1 - p) + p * (1 - Y A)) * log (1 + (p / (1 - p)) * (1 - Y A))) / 2) *
          betaWeight 0 0 A.card U.card := by
      have hadd : (∑ A ∈ U.powerset, ((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) * betaWeight 0 0 A.card U.card) +
          (∑ A ∈ U.powerset, ((1 - p) + p * (1 - Y A)) * log (1 + (p / (1 - p)) * (1 - Y A)) * betaWeight 0 0 A.card U.card) =
          2 * ∑ A ∈ U.powerset,
            ((((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) +
              ((1 - p) + p * (1 - Y A)) * log (1 + (p / (1 - p)) * (1 - Y A))) / 2) *
            betaWeight 0 0 A.card U.card := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring
      linarith
    rw [havg]
    have hchord : ∑ A ∈ U.powerset,
        ((((1 - p) + p * Y A) * log (1 + (p / (1 - p)) * Y A) +
          ((1 - p) + p * (1 - Y A)) * log (1 + (p / (1 - p)) * (1 - Y A))) / 2) *
        betaWeight 0 0 A.card U.card ≤
        ∑ A ∈ U.powerset, (-log (1 - p) / 2 - 6 * p * psi p * Y A * (1 - Y A)) * betaWeight 0 0 A.card U.card :=
      Finset.sum_le_sum fun A hA =>
        mul_le_mul_of_nonneg_right
          (sym_chord_bound hp0 hp1 (hY_nn A (Finset.mem_powerset.mp hA)) (hY_le A (Finset.mem_powerset.mp hA)))
          (betaWeight_nonneg _ _ _ _)
    refine hchord.trans_eq ?_
    have hW00 : ∑ A ∈ U.powerset, betaWeight 0 0 A.card U.card = 1 := by
      rw [sum_powerset_betaWeight U 0 0]; norm_num [Nat.factorial]
    have hY1Y : ∑ A ∈ U.powerset, Y A * (1 - Y A) * betaWeight 0 0 A.card U.card = (1 - ν) / 6 := by
      have h1subν : 1 - ν = ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k := by
        have hsq : (1 : ℝ) = (∑ j ∈ U, s j) * (∑ k ∈ U, s k) := by rw [hs_sum, mul_one]
        rw [Finset.sum_mul] at hsq
        have hsp : ∑ j ∈ U, s j * ∑ k ∈ U, s k =
            (∑ j ∈ U, s j ^ 2) + ∑ j ∈ U, ∑ k ∈ U.erase j, s j * s k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.add_sum_erase _ _ hj, mul_add, Finset.mul_sum, sq]
        dsimp only [ν]; linarith
      have hexp : ∀ A ∈ U.powerset, Y A * (1 - Y A) * betaWeight 0 0 A.card U.card =
          ∑ j ∈ U, ∑ k ∈ U.erase j, if j ∈ A ∧ k ∉ A then s j * s k * betaWeight 0 0 A.card U.card else 0 := fun A hA => by
        have hAU := Finset.mem_powerset.mp hA
        rw [← hY_compl A hAU]
        dsimp only [Y]
        have h1 : (∑ j ∈ A, s j) * (∑ k ∈ U \ A, s k) * betaWeight 0 0 A.card U.card =
            ∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * betaWeight 0 0 A.card U.card := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [h1]
        have h2 : ∑ j ∈ A, ∑ k ∈ U \ A, s j * s k * betaWeight 0 0 A.card U.card =
            ∑ j ∈ U, if j ∈ A then ∑ k ∈ U \ A, s j * s k * betaWeight 0 0 A.card U.card else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAU]
        rw [h2]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hjA : j ∈ A
        · rw [ite_eq_left hjA]
          have hsub : U \ A = (U.erase j).filter (fun k => k ∉ A) := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hkU, hkA⟩ => ⟨⟨fun h => hkA (h ▸ hjA), hkU⟩, hkA⟩, fun ⟨⟨_, hkU⟩, hkA⟩ => ⟨hkU, hkA⟩⟩
          rw [hsub, Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ => by by_cases hkA : k ∉ A <;> simp [hjA, hkA]
        · rw [ite_eq_right hjA]; exact (Finset.sum_eq_zero fun k _ => by simp [hjA]).symm
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hpair : ∀ j ∈ U,
          (∑ A ∈ U.powerset, ∑ k ∈ U.erase j, if j ∈ A ∧ k ∉ A then s j * s k * betaWeight 0 0 A.card U.card else 0) =
          ∑ k ∈ U.erase j, s j * s k * (1 / 6) := fun j hj => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hkU : k ∈ U := (Finset.mem_erase.mp hk).2
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        have hbij : ∑ A ∈ U.powerset.filter (fun A => j ∈ A ∧ k ∉ A), betaWeight 0 0 A.card U.card =
            ∑ T ∈ ((U.erase j).erase k).powerset, betaWeight 1 1 T.card ((U.erase j).erase k).card := by
          refine Finset.sum_bij (fun A _ => A.erase j) ?_ ?_ ?_ ?_
          · intro A hA
            obtain ⟨hAU, hjA, hkA⟩ := Finset.mem_filter.mp hA
            exact Finset.mem_powerset.mpr fun d hd =>
              Finset.mem_erase.mpr ⟨fun h => hkA (h ▸ (Finset.mem_erase.mp hd).2),
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, Finset.mem_powerset.mp hAU (Finset.mem_erase.mp hd).2⟩⟩
          · intro A₁ hA₁ A₂ hA₂ heq
            rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.1,
              ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.1, heq]
          · intro T hT
            have hTsub := Finset.mem_powerset.mp hT
            have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub h)).2).1 rfl
            have hkT : k ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
            refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun d hd => ?_,
              Finset.mem_insert_self j T, ?_⟩, Finset.erase_insert hjT⟩
            · rcases Finset.mem_insert.mp hd with rfl | hdT
              · exact hj
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub hdT)).2).2
            · intro h; rcases Finset.mem_insert.mp h with h' | h'
              · exact hkj h'
              · exact hkT h'
          · intro A hA
            obtain ⟨hAU, hjA, hkA⟩ := Finset.mem_filter.mp hA
            have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨j, hjA⟩
            have hU2 : 2 ≤ U.card := by
              have hsub : ({j, k} : Finset (Fin (b + 2))) ⊆ U := fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx'; exact hj
                rw [Finset.mem_singleton.mp hx']; exact hkU
              have := Finset.card_le_card hsub; rwa [Finset.card_pair hkj.symm] at this
            have hAle : A.card ≤ U.card - 1 := by
              have hsub : A ⊆ U.erase k := fun d hd => Finset.mem_erase.mpr ⟨fun h => hkA (h ▸ hd), Finset.mem_powerset.mp hAU hd⟩
              have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem hkU] at this
            unfold betaWeight
            rw [Finset.card_erase_of_mem hjA, Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj]
            congr 2
            · congr 2 <;> omega
            · congr 1; omega
        rw [hbij, sum_powerset_betaWeight ((U.erase j).erase k) 1 1]; norm_num [Nat.factorial]
      rw [Finset.sum_congr rfl hpair]
      simp_rw [← Finset.sum_mul]; rw [← h1subν]; ring
    have hexp : ∑ A ∈ U.powerset, (-log (1 - p) / 2 - 6 * p * psi p * Y A * (1 - Y A)) * betaWeight 0 0 A.card U.card =
        (-log (1 - p) / 2) * (∑ A ∈ U.powerset, betaWeight 0 0 A.card U.card) -
        6 * p * psi p * (∑ A ∈ U.powerset, Y A * (1 - Y A) * betaWeight 0 0 A.card U.card) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [hexp, hW00, hY1Y]; ring
  -- Evaluate the second powerset sum: split `log ((p / f) * Y A) = log (p / f) + log (Y A)`.
  have hT2 : ∑ A ∈ U.powerset.erase ∅, p * Y A * log ((p / (1 - p)) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1) =
      (1 / 2) * p * log (p / (1 - p)) -
      p * (∑ A ∈ U.powerset.erase ∅, (-Y A * log (Y A)) * betaWeight 0 1 (A.card - 1) (U.card - 1)) := by
    have hsplit : ∀ A ∈ U.powerset.erase ∅,
        p * Y A * log ((p / (1 - p)) * Y A) * betaWeight 0 1 (A.card - 1) (U.card - 1) =
        p * log (p / (1 - p)) * (Y A * betaWeight 0 1 (A.card - 1) (U.card - 1)) -
        p * ((-Y A * log (Y A)) * betaWeight 0 1 (A.card - 1) (U.card - 1)) := fun A hA => by
      have hAU := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
      rcases (hY_nn A hAU).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_mul (div_pos hp0 hf_pos).ne' hpos.ne']; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hYsum : ∑ A ∈ U.powerset.erase ∅, Y A * betaWeight 0 1 (A.card - 1) (U.card - 1) = 1 / 2 := by
      have h1 : ∑ A ∈ U.powerset.erase ∅, Y A * betaWeight 0 1 (A.card - 1) (U.card - 1) =
          ∑ l ∈ U, s l * ∑ S ∈ (U.erase l).powerset, betaWeight 0 1 S.card (U.erase l).card := by
        have hsp : ∀ A ∈ U.powerset.erase ∅, Y A * betaWeight 0 1 (A.card - 1) (U.card - 1) =
            ∑ l ∈ U, if l ∈ A then s l * betaWeight 0 1 (A.card - 1) (U.card - 1) else 0 := fun A hA => by
          dsimp only [Y]; rw [Finset.sum_mul, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2)]
        rw [Finset.sum_congr rfl hsp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun A _ => A.erase l) ?_ ?_ ?_ ?_
        · intro A hA
          obtain ⟨hAU, hlA⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_powerset.mpr fun d hd =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,
              Finset.mem_powerset.mp (Finset.mem_erase.mp hAU).2 (Finset.mem_erase.mp hd).2⟩
        · intro A₁ hA₁ A₂ hA₂ heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2, heq]
        · intro S hS
          have hSU := Finset.mem_powerset.mp hS
          have hlS : l ∉ S := fun h => (Finset.mem_erase.mp (hSU h)).1 rfl
          refine ⟨insert l S, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨(Finset.insert_nonempty l S).ne_empty, Finset.mem_powerset.mpr fun d hd => ?_⟩,
            Finset.mem_insert_self l S⟩, Finset.erase_insert hlS⟩
          rcases Finset.mem_insert.mp hd with rfl | hdS
          · exact hl
          · exact (Finset.mem_erase.mp (hSU hdS)).2
        · intro A hA
          obtain ⟨hAU, hlA⟩ := Finset.mem_filter.mp hA
          rw [Finset.card_erase_of_mem hlA, Finset.card_erase_of_mem hl]
      rw [h1]
      have h2 : ∀ l ∈ U, ∑ S ∈ (U.erase l).powerset, betaWeight 0 1 S.card (U.erase l).card = 1 / 2 := fun l _ => by
        rw [sum_powerset_betaWeight (U.erase l) 0 1]; norm_num [Nat.factorial]
      rw [Finset.sum_congr rfl fun l hl => by rw [h2 l hl], ← Finset.sum_mul, hs_sum, one_mul]
    rw [hYsum]; ring
  have hbr := row_bracket_ge U hp0 hp1 hs_nn hs_sum
  have hlog_pf : log (p / (1 - p)) = log p - log (1 - p) := Real.log_div hp0.ne' hf_pos.ne'
  have hH_eq : -(1 / 2) * p * log (p / (1 - p)) - log (1 - p) / 2 = binH p / 2 := by
    rw [hlog_pf, binH]; ring
  dsimp only [Y, ν] at hT1 hT2 hbr
  have hmul_br := mul_le_mul_of_nonneg_left hbr hp0.le
  linarith [hexact, hT1, hT2, hmul_br, hH_eq]

/-- Isolated rows (`moveProb M i = 0`) have `baselineRow M u i = 0` and `gain (x i) = 0`. -/
private lemma isolated_row_zero {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M)
    {x u : Fin (b + 2) → ℝ} (hs : Scales M x u)
    {i : Fin (b + 2)} (hp0 : moveProb M i = 0) :
    baselineRow M u i = 0 ∧ gain (x i) = 0 ∧ ∀ j, M i j = 0 := by
  have hM0 : ∀ j : Fin (b + 2), M i j = 0 := fun j => by
    by_cases hji : j = i
    · rw [hji, hdiag i]
    · by_contra hne
      have hpos := lt_of_le_of_ne (hnn i j) (Ne.symm hne)
      have hc := edge_probs_constraints hsym hdiag hnn hcap hcrit hpos
      linarith [hc.1.1]
  have hr0 : Balance.radius (x i) = 0 := by
    rw [hs.balanced i]
    exact Finset.sum_eq_zero fun j _ => by rw [hM0 j, zero_mul]
  have hx0 : x i = 0 := by
    have h1 : x i ^ 2 / (1 + x i) = 0 := hr0
    have hden : (1 + x i) ≠ 0 := by linarith [hs.nonneg i]
    rw [div_eq_zero_iff] at h1
    rcases h1 with hsq | h0
    · exact sq_eq_zero_iff.mp hsq
    · exact absurd h0 hden
  have hgain0 : gain (x i) = 0 := by
    rw [hx0, gain, Panels.phi_zero, Panels.cost]; simp
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hbase0 : baselineRow M u i = 0 := by
    unfold baselineRow
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ord _ => Finset.sum_eq_zero fun σ _ => ?_)
    rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσ
    · simp [← h0]
    · have hσi : σ i = i := by
        by_contra hne
        have hsup := hlaw.supported σ hσ i
        have hne' : i ≠ σ i := Ne.symm hne
        simp only [Matrix.add_apply, Matrix.one_apply_ne hne', zero_add, hM0 (σ i)] at hsup
        exact lt_irrefl 0 hsup
      have hW1 : (Matrix.of fun r c => (1 + M) r c * (u c / u r)) i (σ i) = 1 := by
        rw [hσi]; simp [hdiag i, (hs.positive i).ne']
      have harr0 : ∀ d ≠ i, arrowProb M i d = 0 := fun d hdi => by
        have hle : arrowProb M i d ≤ moveProb M i := arrowProb_le_moveProb hnn hdi.symm
        exact le_antisymm (by linarith) (Finset.sum_nonneg fun τ _ => hlaw.nonneg τ)
      have hZ1 : ∑ d ∈ avail (hist ord i σ), baseWeight M i d = 1 := by
        have hav : i ∈ avail (hist ord i σ) := by
          have := apply_mem_avail_hist ord i σ; rwa [hσi] at this
        rw [← Finset.add_sum_erase _ _ hav]
        have hrest0 : ∑ d ∈ (avail (hist ord i σ)).erase i, baseWeight M i d = 0 :=
          Finset.sum_eq_zero fun d hd => by
            have hdi := (Finset.mem_erase.mp hd).1
            simp [baseWeight, hdi, harr0 d hdi]
        rw [show baseWeight M i i = 1 from by simp [baseWeight], hrest0, add_zero]
      have hq1 : basePredQ M i (hist ord i σ) (σ i) = 1 := by
        have hav := apply_mem_avail_hist ord i σ
        rw [basePredQ, ite_eq_left hav, hZ1, ite_eq_left zero_lt_one, hσi,
          show baseWeight M i i = 1 from by simp [baseWeight], div_one]
      rw [hW1, hq1, sub_self, mul_zero]
  exact ⟨hbase0, hgain0, hM0⟩

/-- Reduction of `TwoEnds.EdgeEntropy` (Lemma 6.1) to the pure 4D scalar inequality (Eq. (r6)). -/
theorem edge_entropy_of_scalar
    (hscalar : ∀ p q h w δ z : ℝ,
      0 < p → p < 1 → 0 < q → q < 1 →
      0 < w → w ≤ 1 →
      0 < h → 2 * h ≤ w → h ≤ p → h ≤ q →
      0 ≤ δ → 0 ≤ z → z = w ^ 2 * δ → z ≤ δ → z ≤ h → z ≤ 1 / 3 →
      0 ≤ 1 - p - δ → 0 ≤ 1 - q - δ → 0 ≤ p + q - 1 + δ - 2 * h + z →
      min (2 * h) (1 / 3) ≤ p + q - 2 * h →
      2 * h ≤ 1 + p - q → 2 * h - p ≤ z →
      ∃ l : ℝ, (l = 1 ∨ l = 22 / 25) ∧
        ∀ x_i x_j : ℝ, 0 < x_i → 0 < x_j →
          (l * log (Balance.radius x_i) + (binH p / 2 - gain x_i) / p) +
          (l * log (Balance.radius x_j) + (binH q / 2 - gain x_j) / q) -
          Ffn p (h / p) - Ffn q (h / q) -
          (1 - l) * log ((h / p) * (h / q)) +
          2 * (l * log l - l + 1) ≤
          (edgeSavingVal p q h δ z + edgeSavingVal q p h δ z) / (6 * h)) :
    TwoEnds.EdgeEntropy := by
  intro b M hsym hdiag hnn hcap hcrit x u hs
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  have hpred := predictor_gibbs_bound hsym hdiag hnn hcap hcrit hs.positive
  suffices hdiff :
      ∑ i : Fin (b + 2), (baselineRow M u i - gain (x i)) ≤
      (1 / 6) * ∑ i : Fin (b + 2), ∑ j : Fin (b + 2),
        if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0 by
    rw [Finset.sum_sub_distrib] at hdiff; linarith
  -- Define per-ordered-edge allocation `alloc i j` (zero if `i = j` or `M i j = 0`).
  let alloc : Fin (b + 2) → Fin (b + 2) → ℝ := fun i j =>
    if i ≠ j ∧ 0 < M i j then
      let p := moveProb M i
      let h := arrowProb M i j
      let r := Balance.radius (x i)
      let s := h / p
      let Q := M i j * (u j / u i) / r
      let ζ := Q / s
      h * (log r + (binH p / 2 - gain (x i)) / p - Ffn p s + (log ζ - ζ + 1))
    else 0
  have hrow_alloc : ∀ i : Fin (b + 2), baselineRow M u i - gain (x i) ≤ ∑ j : Fin (b + 2), alloc i j := fun i => by
    have hp_nn : 0 ≤ moveProb M i := by
      rw [← arrowProb_sum_ne hnn i]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => hlaw.nonneg σ
    rcases hp_nn.eq_or_lt with hp0 | hp_pos
    · obtain ⟨hb0, hg0, hM0⟩ := isolated_row_zero hsym hdiag hnn hcap hcrit hs hp0.symm
      rw [hb0, hg0, sub_zero]
      have h0 : ∑ j : Fin (b + 2), alloc i j = 0 :=
        Finset.sum_eq_zero fun j _ => by dsimp only [alloc]; rw [ite_eq_right (fun h => by linarith [hM0 j, h.2])]
      rw [h0]
    · obtain ⟨hr_pos, hrow⟩ := baselineRow_le hdiag hnn hs.positive hp_pos
      have hr_eq : (∑ j ∈ Finset.univ.erase i, M i j * (u j / u i)) = Balance.radius (x i) := by
        rw [hs.balanced i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_mul, zero_add]
      rw [hr_eq] at hr_pos hrow
      -- Show `j ≠ i ∧ M i j = 0` implies `arrowProb M i j = 0`.
      have harr_zero : ∀ j : Fin (b + 2), j ≠ i → M i j = 0 → arrowProb M i j = 0 := fun j hji hM0 => by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hσi : σ i = j := (Finset.mem_filter.mp hσ).2
        rcases (hlaw.nonneg σ).eq_or_lt with h0 | hσpos
        · exact h0.symm
        · exfalso
          have hsup := hlaw.supported σ hσpos i
          rw [hσi] at hsup
          simp only [Matrix.add_apply, Matrix.one_apply_ne hji.symm, zero_add, hM0] at hsup
          exact lt_irrefl 0 hsup
      have hsum_alloc : ∑ j : Fin (b + 2), alloc i j =
          moveProb M i * log (Balance.radius (x i)) + binH (moveProb M i) / 2 - gain (x i) -
          moveProb M i * (∑ j ∈ Finset.univ.erase i, (arrowProb M i j / moveProb M i) * Ffn (moveProb M i) (arrowProb M i j / moveProb M i)) -
          moveProb M i * (∑ j ∈ Finset.univ.erase i, (arrowProb M i j / moveProb M i) *
            log ((arrowProb M i j / moveProb M i) / (M i j * (u j / u i) / Balance.radius (x i)))) := by
        -- First compute `∑_{j : i ≠ j ∧ 0 < M i j} arrowProb M i j = moveProb M i` and `∑ Q = 1`.
        have hsum_h : ∑ j : Fin (b + 2), (if i ≠ j ∧ 0 < M i j then arrowProb M i j else 0) = moveProb M i := by
          rw [← arrowProb_sum_ne hnn i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [ite_eq_right (fun h => h.1 rfl), zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji := (Finset.mem_erase.mp hj).1
          by_cases hM : 0 < M i j
          · rw [ite_eq_left ⟨hji.symm, hM⟩]
          · have hM0 : M i j = 0 := le_antisymm (not_lt.mp hM) (hnn i j)
            rw [ite_eq_right (fun h => hM h.2), harr_zero j hji hM0]
        have hsum_Q : ∑ j : Fin (b + 2),
            (if i ≠ j ∧ 0 < M i j then M i j * (u j / u i) / Balance.radius (x i) else 0) = 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (fun h => h.1 rfl), zero_add]
          have hcongr : ∑ j ∈ Finset.univ.erase i,
              (if i ≠ j ∧ 0 < M i j then M i j * (u j / u i) / Balance.radius (x i) else 0) =
              ∑ j ∈ Finset.univ.erase i, M i j * (u j / u i) / Balance.radius (x i) :=
            Finset.sum_congr rfl fun j hj => by
              have hji := (Finset.mem_erase.mp hj).1
              by_cases hM : 0 < M i j
              · rw [ite_eq_left ⟨hji.symm, hM⟩]
              · have hM0 : M i j = 0 := le_antisymm (not_lt.mp hM) (hnn i j)
                rw [ite_eq_right (fun h => hM h.2), hM0, zero_mul, zero_div]
          rw [hcongr, ← Finset.sum_div, hr_eq, div_self hr_pos.ne']
        -- Rewrite `alloc i j` cleanly!
        have hrewrite : ∀ j : Fin (b + 2), alloc i j =
            (if i ≠ j ∧ 0 < M i j then arrowProb M i j else 0) *
              (log (Balance.radius (x i)) + (binH (moveProb M i) / 2 - gain (x i)) / moveProb M i) -
            (if i ≠ j ∧ 0 < M i j then arrowProb M i j * Ffn (moveProb M i) (arrowProb M i j / moveProb M i) else 0) -
            (if i ≠ j ∧ 0 < M i j then arrowProb M i j *
              log ((arrowProb M i j / moveProb M i) / (M i j * (u j / u i) / Balance.radius (x i))) else 0) -
            moveProb M i * (if i ≠ j ∧ 0 < M i j then M i j * (u j / u i) / Balance.radius (x i) else 0) +
            (if i ≠ j ∧ 0 < M i j then arrowProb M i j else 0) := fun j => by
          dsimp only [alloc]
          by_cases h : i ≠ j ∧ 0 < M i j
          · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
            have hc := edge_probs_constraints hsym hdiag hnn hcap hcrit h.2
            have hh_pos : 0 < arrowProb M i j := hc.2.2.1.1
            have hs_pos : 0 < arrowProb M i j / moveProb M i := div_pos hh_pos hp_pos
            have hQ_pos : 0 < M i j * (u j / u i) / Balance.radius (x i) :=
              div_pos (mul_pos h.2 (div_pos (hs.positive j) (hs.positive i))) hr_pos
            have hlog_inv : log ((M i j * (u j / u i) / Balance.radius (x i)) / (arrowProb M i j / moveProb M i)) =
                -log ((arrowProb M i j / moveProb M i) / (M i j * (u j / u i) / Balance.radius (x i))) := by
              rw [← Real.log_inv, inv_div]
            have hζ_mul : arrowProb M i j * ((M i j * (u j / u i) / Balance.radius (x i)) / (arrowProb M i j / moveProb M i)) =
                moveProb M i * (M i j * (u j / u i) / Balance.radius (x i)) := by
              field_simp [hp_pos.ne', hh_pos.ne']
            rw [hlog_inv]
            linarith [hζ_mul]
          · simp [h]
        simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hsum_h, hsum_Q]
        have hF_eq : ∑ j : Fin (b + 2),
            (if i ≠ j ∧ 0 < M i j then arrowProb M i j * Ffn (moveProb M i) (arrowProb M i j / moveProb M i) else 0) =
            moveProb M i * ∑ j ∈ Finset.univ.erase i,
              (arrowProb M i j / moveProb M i) * Ffn (moveProb M i) (arrowProb M i j / moveProb M i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (fun h => h.1 rfl), zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji := (Finset.mem_erase.mp hj).1
          by_cases hM : 0 < M i j
          · rw [ite_eq_left ⟨hji.symm, hM⟩]; field_simp [hp_pos.ne']
          · have hM0 : M i j = 0 := le_antisymm (not_lt.mp hM) (hnn i j)
            rw [ite_eq_right (fun h => hM h.2), harr_zero j hji hM0, zero_div, zero_mul, mul_zero]
        have hE_eq : ∑ j : Fin (b + 2),
            (if i ≠ j ∧ 0 < M i j then arrowProb M i j *
              log ((arrowProb M i j / moveProb M i) / (M i j * (u j / u i) / Balance.radius (x i))) else 0) =
            moveProb M i * ∑ j ∈ Finset.univ.erase i,
              (arrowProb M i j / moveProb M i) *
                log ((arrowProb M i j / moveProb M i) / (M i j * (u j / u i) / Balance.radius (x i))) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right (fun h => h.1 rfl), zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji := (Finset.mem_erase.mp hj).1
          by_cases hM : 0 < M i j
          · rw [ite_eq_left ⟨hji.symm, hM⟩]; field_simp [hp_pos.ne']
          · have hM0 : M i j = 0 := le_antisymm (not_lt.mp hM) (hnn i j)
            rw [ite_eq_right (fun h => hM h.2), harr_zero j hji hM0, zero_div, zero_mul, mul_zero]
        have hlin : moveProb M i * (log (Balance.radius (x i)) + (binH (moveProb M i) / 2 - gain (x i)) / moveProb M i) =
            moveProb M i * log (Balance.radius (x i)) + binH (moveProb M i) / 2 - gain (x i) := by
          field_simp [hp_pos.ne']; ring
        rw [hF_eq, hE_eq, hlin]
        ring
      dsimp only at hrow
      linarith
  -- Pair `(i, j)` with `(j, i)` and apply `hscalar`!
  have hpair_le : ∀ i j : Fin (b + 2),
      alloc i j + alloc j i ≤
      (1 / 6) * ((if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0) +
        (if j ≠ i ∧ 0 < M j i then edgeSaving M j i else 0)) := fun i j => by
    by_cases h : i ≠ j ∧ 0 < M i j
    · have h' : j ≠ i ∧ 0 < M j i := ⟨h.1.symm, by rw [← hsym.apply j i]; exact h.2⟩
      have hc := edge_probs_constraints hsym hdiag hnn hcap hcrit h.2
      have hsym_h : arrowProb M j i = arrowProb M i j := arrowProb_symm hsym j i
      have hsym_δ : doubleFixProb M j i = doubleFixProb M i j := by
        unfold doubleFixProb; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hsym_z : doubleArrowProb M j i = doubleArrowProb M i j := by
        unfold doubleArrowProb; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hMji : M j i = M i j := hsym.apply i j
      have hh_p : arrowProb M i j ≤ moveProb M i := arrowProb_le_moveProb hnn h.1
      have hh_q : arrowProb M i j ≤ moveProb M j := hsym_h ▸ arrowProb_le_moveProb hnn h.1.symm
      have hzw : doubleArrowProb M i j = M i j ^ 2 * doubleFixProb M i j :=
        doubleArrow_eq_sq_doubleFix hsym hdiag h.1
      obtain ⟨l, hl_cases, hsc⟩ := hscalar
        (moveProb M i) (moveProb M j) (arrowProb M i j) (M i j) (doubleFixProb M i j) (doubleArrowProb M i j)
        hc.1.1 hc.1.2 hc.2.1.1 hc.2.1.2 h.2 (hcap i j) hc.2.2.1.1 (by linarith [hc.2.2.1.2])
        hh_p hh_q (hc.2.2.2.1.1.trans hc.2.2.2.1.2.1) hc.2.2.2.1.1 hzw
        hc.2.2.2.1.2.1 hc.2.2.2.1.2.2.1 hc.2.2.2.1.2.2.2
        hc.2.2.2.2.1.2.1 hc.2.2.2.2.1.2.2.1 hc.2.2.2.2.1.2.2.2
        hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2
      have hl_pos : 0 < l := by rcases hl_cases with rfl | rfl <;> norm_num
      have h1l_nn : 0 ≤ 1 - l := by rcases hl_cases with rfl | rfl <;> norm_num
      have hri_pos : 0 < Balance.radius (x i) := by
        rw [hs.balanced i]
        exact lt_of_lt_of_le (mul_pos h.2 (div_pos (hs.positive j) (hs.positive i)))
          (Finset.single_le_sum (fun k _ => mul_nonneg (hnn i k) (div_pos (hs.positive k) (hs.positive i)).le)
            (Finset.mem_univ j))
      have hrj_pos : 0 < Balance.radius (x j) := by
        rw [hs.balanced j]
        exact lt_of_lt_of_le (mul_pos h'.2 (div_pos (hs.positive i) (hs.positive j)))
          (Finset.single_le_sum (fun k _ => mul_nonneg (hnn j k) (div_pos (hs.positive k) (hs.positive j)).le)
            (Finset.mem_univ i))
      have hxi_pos : 0 < x i := by
        rcases (hs.nonneg i).eq_or_lt with h0 | hpos
        · exfalso; rw [← h0, Balance.radius] at hri_pos; norm_num at hri_pos
        · exact hpos
      have hxj_pos : 0 < x j := by
        rcases (hs.nonneg j).eq_or_lt with h0 | hpos
        · exfalso; rw [← h0, Balance.radius] at hrj_pos; norm_num at hrj_pos
        · exact hpos
      have hsc_ij := hsc (x i) (x j) hxi_pos hxj_pos
      have hh_pos : 0 < arrowProb M i j := hc.2.2.1.1
      set s_ij := arrowProb M i j / moveProb M i
      set s_ji := arrowProb M i j / moveProb M j
      set ζ_ij := (M i j * (u j / u i) / Balance.radius (x i)) / s_ij
      set ζ_ji := (M i j * (u i / u j) / Balance.radius (x j)) / s_ji
      have hs_ij_pos : 0 < s_ij := div_pos hh_pos hc.1.1
      have hs_ji_pos : 0 < s_ji := div_pos hh_pos hc.2.1.1
      have hζ_ij_pos : 0 < ζ_ij :=
        div_pos (div_pos (mul_pos h.2 (div_pos (hs.positive j) (hs.positive i))) hri_pos) hs_ij_pos
      have hζ_ji_pos : 0 < ζ_ji :=
        div_pos (div_pos (mul_pos h.2 (div_pos (hs.positive i) (hs.positive j))) hrj_pos) hs_ji_pos
      have hri_eq : Balance.radius (x i) = M i j * (u j / u i) / (s_ij * ζ_ij) := by
        dsimp only [ζ_ij]; field_simp [hri_pos.ne', hs_ij_pos.ne', h.2.ne', (hs.positive i).ne', (hs.positive j).ne']
      have hrj_eq : Balance.radius (x j) = M i j * (u i / u j) / (s_ji * ζ_ji) := by
        dsimp only [ζ_ji]; field_simp [hrj_pos.ne', hs_ji_pos.ne', h.2.ne', (hs.positive i).ne', (hs.positive j).ne']
      have hlog_ri : log (Balance.radius (x i)) =
          log (M i j) + (log (u j) - log (u i)) - log s_ij - log ζ_ij := by
        conv_lhs => rw [hri_eq]
        rw [Real.log_div (mul_pos h.2 (div_pos (hs.positive j) (hs.positive i))).ne' (mul_pos hs_ij_pos hζ_ij_pos).ne',
          Real.log_mul h.2.ne' (div_pos (hs.positive j) (hs.positive i)).ne',
          Real.log_div (hs.positive j).ne' (hs.positive i).ne',
          Real.log_mul hs_ij_pos.ne' hζ_ij_pos.ne']
        ring
      have hlog_rj : log (Balance.radius (x j)) =
          log (M i j) + (log (u i) - log (u j)) - log s_ji - log ζ_ji := by
        conv_lhs => rw [hrj_eq]
        rw [Real.log_div (mul_pos h.2 (div_pos (hs.positive i) (hs.positive j))).ne' (mul_pos hs_ji_pos hζ_ji_pos).ne',
          Real.log_mul h.2.ne' (div_pos (hs.positive i) (hs.positive j)).ne',
          Real.log_div (hs.positive i).ne' (hs.positive j).ne',
          Real.log_mul hs_ji_pos.ne' hζ_ji_pos.ne']
        ring
      have hlog_M : (1 - l) * log (M i j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1l_nn (Real.log_nonpos h.2.le (hcap i j))
      have hsup1 := sup_l_log_sub hl_pos hζ_ij_pos
      have hsup2 := sup_l_log_sub hl_pos hζ_ji_pos
      have hlog_prod : log (s_ij * s_ji) = log s_ij + log s_ji :=
        Real.log_mul hs_ij_pos.ne' hs_ji_pos.ne'
      have halloc_sum : alloc i j + alloc j i =
          arrowProb M i j *
            ((log (Balance.radius (x i)) + (binH (moveProb M i) / 2 - gain (x i)) / moveProb M i - Ffn (moveProb M i) s_ij +
              (log ζ_ij - ζ_ij + 1)) +
             (log (Balance.radius (x j)) + (binH (moveProb M j) / 2 - gain (x j)) / moveProb M j - Ffn (moveProb M j) s_ji +
              (log ζ_ji - ζ_ji + 1))) := by
        dsimp only [alloc]
        rw [ite_eq_left h, ite_eq_left h', hsym_h, hMji]
        dsimp only [s_ij, s_ji, ζ_ij, ζ_ji]; ring
      rw [halloc_sum, ite_eq_left h, ite_eq_left h', edgeSaving_eq_val, edgeSaving_eq_val,
        hsym_h, hsym_δ, hsym_z]
      have hmid :
          (log (Balance.radius (x i)) + (binH (moveProb M i) / 2 - gain (x i)) / moveProb M i - Ffn (moveProb M i) s_ij +
            (log ζ_ij - ζ_ij + 1)) +
          (log (Balance.radius (x j)) + (binH (moveProb M j) / 2 - gain (x j)) / moveProb M j - Ffn (moveProb M j) s_ji +
            (log ζ_ji - ζ_ji + 1)) ≤
          (edgeSavingVal (moveProb M i) (moveProb M j) (arrowProb M i j) (doubleFixProb M i j) (doubleArrowProb M i j) +
           edgeSavingVal (moveProb M j) (moveProb M i) (arrowProb M i j) (doubleFixProb M i j) (doubleArrowProb M i j)) /
            (6 * arrowProb M i j) := by
        have hsplit_r : log (Balance.radius (x i)) + log (Balance.radius (x j)) =
            l * log (Balance.radius (x i)) + l * log (Balance.radius (x j)) +
            (1 - l) * (log (Balance.radius (x i)) + log (Balance.radius (x j))) := by ring
        have hcancel : (1 - l) * (log (Balance.radius (x i)) + log (Balance.radius (x j))) =
            2 * ((1 - l) * log (M i j)) - (1 - l) * log (s_ij * s_ji) - (1 - l) * log ζ_ij - (1 - l) * log ζ_ji := by
          rw [hlog_ri, hlog_rj, hlog_prod]; ring
        linarith [hsplit_r, hcancel, hlog_M, hsup1, hsup2, hsc_ij]
      have hmul := mul_le_mul_of_nonneg_left hmid hh_pos.le
      refine hmul.trans_eq ?_
      field_simp [hh_pos.ne']
    · have h' : ¬ (j ≠ i ∧ 0 < M j i) := fun ⟨hne, hM⟩ => h ⟨hne.symm, by rw [hsym.apply j i]; exact hM⟩
      dsimp only [alloc]
      rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h']
      simp
  have h1 : ∑ i : Fin (b + 2), (baselineRow M u i - gain (x i)) ≤
      ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), alloc i j :=
    Finset.sum_le_sum fun i _ => hrow_alloc i
  have h2 : 2 * ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), alloc i j =
      ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), (alloc i j + alloc j i) := by
    have hcomm : ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), alloc j i =
        ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), alloc i j := Finset.sum_comm
    have hadd : (∑ i : Fin (b + 2), ∑ j : Fin (b + 2), alloc i j) +
        (∑ i : Fin (b + 2), ∑ j : Fin (b + 2), alloc j i) =
        ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), (alloc i j + alloc j i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
    linarith
  have h3 : ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), (alloc i j + alloc j i) ≤
      (1 / 6) * ∑ i : Fin (b + 2), ∑ j : Fin (b + 2),
        ((if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0) +
         (if j ≠ i ∧ 0 < M j i then edgeSaving M j i else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpair_le i j
  have h4 : ∑ i : Fin (b + 2), ∑ j : Fin (b + 2),
      ((if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0) +
       (if j ≠ i ∧ 0 < M j i then edgeSaving M j i else 0)) =
      2 * ∑ i : Fin (b + 2), ∑ j : Fin (b + 2),
        if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0 := by
    simp_rw [Finset.sum_add_distrib]
    have hcomm : ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), (if j ≠ i ∧ 0 < M j i then edgeSaving M j i else 0) =
        ∑ i : Fin (b + 2), ∑ j : Fin (b + 2), (if i ≠ j ∧ 0 < M i j then edgeSaving M i j else 0) := Finset.sum_comm
    linarith
  linarith

end RowEntropyBound

end TwoEnds
end Lieb
