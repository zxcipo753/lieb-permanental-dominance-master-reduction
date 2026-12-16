module

public import LiebMasterReductionLean.LowWalks

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical Matrix.Norms.L2Operator
namespace Lieb

namespace Low
open Real Set

section ReturnBound

def mu0 : ℝ := 7 / 10
def z0 : ℝ := 4 / 10

def ellS (s : ℝ) : ℝ := s * mu0
def piS (s : ℝ) : ℝ := 1 + ellS s ^ 2
def dS (s : ℝ) : ℝ := 1 + ellS s ^ 2 / (2 * piS s)
def sigmaS (s : ℝ) : ℝ := 1 / (piS s * (1 + dS s) * dS s ^ 2)
def gS (s : ℝ) : ℝ := 1 / (piS s * (1 + dS s)) + 1 / (dS s + s * z0)
def aS (s : ℝ) : ℝ := s ^ 2 * gS s / (1 - ellS s)
def cS (s : ℝ) : ℝ := s * (1 / mu0 + s) / (1 - ellS s)

theorem ellS_lt_one {s : ℝ} (hs1 : s ≤ 1) : ellS s < 1 := by
  unfold ellS mu0; linarith

theorem piS_pos (s : ℝ) : 0 < piS s := by unfold piS; positivity
theorem dS_pos (s : ℝ) : 0 < dS s := by unfold dS; have := piS_pos s; positivity
theorem gS_pos {s : ℝ} (hs0 : 0 ≤ s) : 0 < gS s := by
  unfold gS z0
  have h1 := piS_pos s; have h2 := dS_pos s
  positivity

theorem piS_mono {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂) : piS s₁ ≤ piS s₂ := by
  unfold piS ellS mu0; nlinarith

theorem dS_mono {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂) : dS s₁ ≤ dS s₂ := by
  unfold dS
  have hpi1 := piS_pos s₁; have hpi2 := piS_pos s₂
  have he1 : 0 ≤ ellS s₁ := mul_nonneg h0 (by unfold mu0; norm_num)
  have he : ellS s₁ ^ 2 ≤ ellS s₂ ^ 2 := by unfold ellS mu0; nlinarith
  have hsub : ellS s₂ ^ 2 / (2 * piS s₂) - ellS s₁ ^ 2 / (2 * piS s₁) =
      (ellS s₂ ^ 2 - ellS s₁ ^ 2) / (2 * piS s₁ * piS s₂) := by
    unfold piS; field_simp [hpi1.ne', hpi2.ne']; ring
  have hnn : 0 ≤ (ellS s₂ ^ 2 - ellS s₁ ^ 2) / (2 * piS s₁ * piS s₂) :=
    div_nonneg (by linarith) (by positivity)
  linarith

theorem gS_anti {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂) : gS s₂ ≤ gS s₁ := by
  unfold gS
  have hpi := piS_mono h0 h
  have hd := dS_mono h0 h
  have hpi1 := piS_pos s₁; have hd1 := dS_pos s₁
  have h1 : 1 / (piS s₂ * (1 + dS s₂)) ≤ 1 / (piS s₁ * (1 + dS s₁)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hpi (by linarith) (by linarith) (piS_pos s₂).le)
  have h2 : 1 / (dS s₂ + s₂ * z0) ≤ 1 / (dS s₁ + s₁ * z0) :=
    one_div_le_one_div_of_le (by unfold z0; nlinarith)
      (by unfold z0; linarith)
  linarith

theorem sigma_div_piSq_anti {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    sigmaS s₂ / piS s₂ ^ 2 ≤ sigmaS s₁ / piS s₁ ^ 2 := by
  unfold sigmaS
  rw [div_div, div_div]
  have hpi := piS_mono h0 h
  have hd := dS_mono h0 h
  have hpi1 := piS_pos s₁; have hd1 := dS_pos s₁
  have hpi2 := piS_pos s₂; have hd2 := dS_pos s₂
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hA : piS s₁ * (1 + dS s₁) ≤ piS s₂ * (1 + dS s₂) :=
    mul_le_mul hpi (by linarith) (by linarith) hpi2.le
  have hB : dS s₁ ^ 2 ≤ dS s₂ ^ 2 := pow_le_pow_left₀ hd1.le hd 2
  have hC : piS s₁ ^ 2 ≤ piS s₂ ^ 2 := pow_le_pow_left₀ hpi1.le hpi 2
  exact mul_le_mul (mul_le_mul hA hB (sq_nonneg _) (by positivity)) hC (sq_nonneg _) (by positivity)

theorem aS_lower {l h s : ℝ} (hl0 : 0 ≤ l) (hls : l ≤ s) (hsh : s ≤ h) (hh1 : h ≤ 1) :
    l ^ 2 * gS h / (1 - ellS l) ≤ aS s := by
  unfold aS
  have h1l : 0 < 1 - ellS l := sub_pos.mpr (ellS_lt_one (hls.trans (hsh.trans hh1)))
  have h1s : 0 < 1 - ellS s := sub_pos.mpr (ellS_lt_one (hsh.trans hh1))
  have hden : 1 - ellS s ≤ 1 - ellS l := by unfold ellS mu0; linarith
  have hnum : l ^ 2 * gS h ≤ s ^ 2 * gS s :=
    mul_le_mul (pow_le_pow_left₀ hl0 hls 2) (gS_anti (hl0.trans hls) hsh)
      (gS_pos (hl0.trans (hls.trans hsh))).le (sq_nonneg s)
  exact (div_le_div_of_nonneg_right hnum h1l.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg s) (gS_pos (hl0.trans hls)).le) h1s hden)

theorem cS_mono {l s : ℝ} (hl0 : 0 ≤ l) (hls : l ≤ s) (hs1 : s ≤ 1) :
    cS l ≤ cS s := by
  unfold cS
  have h1l : 0 < 1 - ellS l := sub_pos.mpr (ellS_lt_one (hls.trans hs1))
  have h1s : 0 < 1 - ellS s := sub_pos.mpr (ellS_lt_one hs1)
  have hden : 1 - ellS s ≤ 1 - ellS l := by unfold ellS mu0; linarith
  have hnum : l * (1 / mu0 + l) ≤ s * (1 / mu0 + s) := by
    unfold mu0; nlinarith
  have hs0 : 0 ≤ s := hl0.trans hls
  exact (div_le_div_of_nonneg_right hnum h1l.le).trans
    (div_le_div_of_nonneg_left (by unfold mu0; positivity) h1s hden)

/-- Convexity of `u^2 / d` for `d > 0`. -/
theorem sq_div_convex {u₀ u₁ d₀ d₁ t : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * u₀ + t * u₁) ^ 2 / ((1 - t) * d₀ + t * d₁) ≤
      (1 - t) * (u₀ ^ 2 / d₀) + t * (u₁ ^ 2 / d₁) := by
  have hd : 0 < (1 - t) * d₀ + t * d₁ := by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · linarith
    · nlinarith only [hd₀, hd₁, ht_pos, ht1]
  rw [div_le_iff₀ hd]
  have hdiff : ((1 - t) * (u₀ ^ 2 / d₀) + t * (u₁ ^ 2 / d₁)) * ((1 - t) * d₀ + t * d₁) -
      ((1 - t) * u₀ + t * u₁) ^ 2 =
      (1 - t) * t * (u₀ * d₁ - u₁ * d₀) ^ 2 / (d₀ * d₁) := by
    field_simp [hd₀.ne', hd₁.ne']; ring
  have hnn : 0 ≤ (1 - t) * t * (u₀ * d₁ - u₁ * d₀) ^ 2 / (d₀ * d₁) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0) (sq_nonneg _)) (mul_pos hd₀ hd₁).le
  linarith

/-- Derivative of `s ↦ (1 + s • N).permanent` equals `∑ i, ∑ j, N i j * cofactor (1 + s • N) i j`. -/
theorem hasDerivAt_perm_scale {b : ℕ} {N : Matrix (Fin b) (Fin b) ℝ} (s : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • N).permanent)
      (∑ i : Fin b, ∑ j : Fin b, N i j * Minors.cofactor (1 + s • N) i j) s := by
  have hperm (t : ℝ) : (1 + t • N).permanent =
      ∑ g : Perm (Fin b), ∏ i : Fin b, ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + t * N i (g i)) := by
    rw [perm_rows]
    refine Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => by simp
  have hprod_deriv : ∀ (g : Perm (Fin b)) (S : Finset (Fin b)),
      HasDerivAt (fun t : ℝ => ∏ i ∈ S, ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + t * N i (g i)))
        (∑ i ∈ S, (∏ r ∈ S.erase i, ((1 : Matrix (Fin b) (Fin b) ℝ) r (g r) + s * N r (g r))) *
          N i (g i)) s := by
    intro g S
    induction S using Finset.induction_on with
    | empty => simpa using hasDerivAt_const s (1 : ℝ)
    | @insert a S ha ih =>
      have hlin : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin b) (Fin b) ℝ) a (g a) + t * N a (g a))
          (N a (g a)) s := by
        simpa using (hasDerivAt_const s ((1 : Matrix (Fin b) (Fin b) ℝ) a (g a))).fun_add
          ((hasDerivAt_id s).mul_const (N a (g a)))
      have hmul := hlin.mul ih
      have hfun_eq : (fun t : ℝ => ∏ i ∈ insert a S, ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + t * N i (g i))) =
          (fun t : ℝ => ((1 : Matrix (Fin b) (Fin b) ℝ) a (g a) + t * N a (g a)) *
            ∏ i ∈ S, ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + t * N i (g i))) :=
        funext fun t => Finset.prod_insert ha
      rw [hfun_eq]
      convert hmul using 1
      rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (N a (g a)), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]), mul_assoc]
  have hsum : HasDerivAt (fun t : ℝ =>
        ∑ g : Perm (Fin b), ∏ i : Fin b, ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + t * N i (g i)))
      (∑ g : Perm (Fin b), ∑ i : Fin b,
        (∏ r ∈ Finset.univ.erase i, ((1 : Matrix (Fin b) (Fin b) ℝ) r (g r) + s * N r (g r))) *
          N i (g i)) s :=
    HasDerivAt.fun_sum fun g _ => hprod_deriv g Finset.univ
  have hfun : (fun t : ℝ => (1 + t • N).permanent) =
      (fun t : ℝ => ∑ g : Perm (Fin b), ∏ i : Fin b,
        ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + t * N i (g i))) := funext hperm
  rw [hfun]
  convert hsum using 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Minors.split_mass (1 + s • N) i (fun j => N i j)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hmass : Minors.mass (1 + s • N) i g =
      ∏ r ∈ Finset.univ.erase i, ((1 : Matrix (Fin b) (Fin b) ℝ) r (g r) + s * N r (g r)) := by
    unfold Minors.mass
    exact Finset.prod_congr rfl fun r _ => by simp
  rw [hmass, mul_comm]

/-- Pointwise derivative bound for `log ((1 + s • N).permanent)` at `s ∈ (0, 1]` with fixed `a_lo, c_lo, b_fn`. -/
theorem deriv_log_perm_le {b : ℕ} {N : Matrix (Fin b) (Fin b) ℝ}
    (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j) (hd : ∀ i, N i i = 0)
    (hN : ‖N‖ ≤ mu0) (hz : ∀ i j, N i j ≤ z0)
    {s a_lo c_lo : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha_nn : 0 ≤ a_lo) (ha_le : a_lo ≤ aS s)
    (hc_nn : 0 ≤ c_lo) (hc_le : c_lo ≤ cS s)
    (bfn : Fin b → ℝ) (hbfn0 : c_lo = 0 → ∀ i, bfn i = 1) :
    let e (i : Fin b) := ∑ r : Fin b, N i r ^ 2
    let p (i j : Fin b) := N i j ^ 2
    let sec (i : Fin b) := if c_lo = 0 ∨ e i = 0 then 0 else (1 - bfn i) ^ 2 / (c_lo * e i)
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => Real.log ((1 + t • N).permanent)) d s ∧
      d ≤ ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
        ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) -
          (sigmaS s / piS s ^ 2) * s ^ 3 * (e j - p i j)) := by
  intro e p sec
  have hsN_sym : (s • N).IsSymm := by
    apply Matrix.IsSymm.ext; intro i j; simp [hs.apply i j]
  have hsN_nn : ∀ i j, 0 ≤ (s • N) i j := fun i j => mul_nonneg hs0.le (hn i j)
  have hsN_diag : ∀ i, (s • N) i i = 0 := fun i => by simp [hd i]
  have hsN_norm : ‖s • N‖ ≤ ellS s := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left hN hs0.le
  have hsN_z : ∀ i j, (s • N) i j ≤ s * z0 := fun i j => mul_le_mul_of_nonneg_left (hz i j) hs0.le
  have hℓ0 : 0 ≤ ellS s := mul_nonneg hs0.le (by unfold mu0; norm_num)
  have hℓp : 0 < ellS s := mul_pos hs0 (by unfold mu0; norm_num)
  have hℓ1 : ellS s < 1 := ellS_lt_one hs1
  have h1ℓ : 0 < 1 - ellS s := sub_pos.mpr hℓ1
  have hZ_pos : 0 < (1 + s • N).permanent := by
    rw [← permSub_univ]; exact permSub_pos hsN_nn hsN_diag _
  have hderiv_Z := hasDerivAt_perm_scale (N := N) s
  have hderiv_log := hderiv_Z.log hZ_pos.ne'
  refine ⟨_, hderiv_log, ?_⟩
  -- Rewrite derivative as (1/s) * ∑ i, J_i / (1 + J_i)
  have hsite (i : Fin b) :
      (∑ j : Fin b, N i j * Minors.cofactor (1 + s • N) i j) / (1 + s • N).permanent ≤
      ∑ j ∈ Finset.univ.erase i, p i j *
        ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) -
          (sigmaS s / piS s ^ 2) * s ^ 3 * (e j - p i j)) := by
    let J := {k : Fin b // k ≠ i}
    let C : Matrix J J ℝ := (s • N).submatrix Subtype.val Subtype.val
    let w : J → ℝ := fun k => (s • N) i k.val
    have hC_sym : C.IsSymm := hsN_sym.submatrix Subtype.val
    have hC_nn : ∀ a b', 0 ≤ C a b' := fun a b' => hsN_nn a.val b'.val
    have hC_diag : ∀ a, C a a = 0 := fun a => hsN_diag a.val
    have hC_norm : ‖C‖ ≤ ellS s := (submatrix_norm_le hsN_sym hsN_nn Subtype.val_injective).trans hsN_norm
    have hC_z : ∀ a b', C a b' ≤ s * z0 := fun a b' => hsN_z a.val b'.val
    have hZC_pos : 0 < (1 + C).permanent := by
      rw [← permSub_univ]; exact permSub_pos hC_nn hC_diag _
    let quadJ := (∑ k : J, ∑ l : J, w k * Minors.cofactor (1 + C) k l * w l) / (1 + C).permanent
    have hquadJ_nn : 0 ≤ quadJ := div_nonneg
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (hsN_nn i k.val) (Minors.nonneg (Minors.nonnegative hC_nn) k l))
          (hsN_nn i l.val)) hZC_pos.le
    -- Express LHS in terms of quadJ
    have hZ_split := Z_add_one hsN_sym hsN_diag i
    have hZ_exp := Minors.expansion (s • N) i
    have hdiag_eq : Minors.cofactor (1 + s • N) i i = (1 + C).permanent := by
      rw [cofactor_diag_eq_sub]
      congr 1
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [C]
      · have hv : x.val ≠ y.val := fun e' => hxy (Subtype.ext e')
        simp [C, hxy, hv]
    have hnum_eq : ∑ j : Fin b, (s • N) i j * Minors.cofactor (1 + s • N) i j =
        quadJ * (1 + C).permanent := by
      have h1 : (1 + s • N).permanent = (1 + C).permanent + quadJ * (1 + C).permanent := by
        dsimp only [quadJ]
        rw [div_mul_cancel₀ _ hZC_pos.ne']
        exact hZ_split
      linarith
    have hprob_eq : (∑ j : Fin b, N i j * Minors.cofactor (1 + s • N) i j) / (1 + s • N).permanent =
        (quadJ / (1 + quadJ)) / s := by
      have hs_pull : s * ∑ j : Fin b, N i j * Minors.cofactor (1 + s • N) i j =
          ∑ j : Fin b, (s • N) i j * Minors.cofactor (1 + s • N) i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply]; ring
      have hZ_val : (1 + s • N).permanent = (1 + quadJ) * (1 + C).permanent := by
        linarith [hZ_exp, hdiag_eq, hnum_eq]
      rw [hZ_val]
      have hdiv : ∑ j : Fin b, N i j * Minors.cofactor (1 + s • N) i j =
          quadJ * (1 + C).permanent / s := by
        rw [eq_div_iff hs0.ne', mul_comm, hs_pull, hnum_eq]
      rw [hdiv]
      field_simp [hs0.ne', hZC_pos.ne', (show 1 + quadJ ≠ 0 by linarith)]
    rw [hprob_eq]
    -- Compute bVal C k = s^2 * (e k.val - p i k.val)
    have hbVal_eq (k : J) : bVal C k = s ^ 2 * (e k.val - p i k.val) := by
      unfold bVal
      have hsplit : ∑ r : Fin b, N k.val r ^ 2 = N k.val i ^ 2 + ∑ r : J, N k.val r.val ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        exact Finset.sum_subtype (Finset.univ.erase i) (p := fun r => r ≠ i)
          (fun r => by simp [Finset.mem_erase]) _
      have hsum_C : ∑ r : J, C k r ^ 2 = s ^ 2 * ∑ r : J, N k.val r.val ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [C, mul_pow]
      rw [hsum_C]
      dsimp only [e, p]
      rw [hsplit, ← hs.apply k.val i]; ring
    have hy_nn (k : J) : 0 ≤ e k.val - p i k.val := by
      dsimp only [e, p]
      rw [hs.apply k.val i]
      exact sub_nonneg.mpr (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    -- Construct A = diag(d_vec) + (ellS s)⁻¹ • w w^T and y_vec
    let d_vec : J → ℝ := fun k => (1 - ellS s) + gS s * bVal C k
    have hd_pos (k : J) : 0 < d_vec k := by
      dsimp only [d_vec]
      have h1 : 0 ≤ gS s * bVal C k := mul_nonneg (gS_pos hs0.le).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith only [h1ℓ, h1]
    let L : ℝ := ∑ k : J, w k ^ 2 / d_vec k
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hd_pos k).le
    let J0 : ℝ := L / (1 + L / ellS s)
    let A : Matrix J J ℝ := Matrix.diagonal d_vec + (ellS s)⁻¹ • Matrix.vecMulVec w w
    let y_vec : J → ℝ := fun k => (w k / d_vec k) / (1 + L / ellS s)
    have hAsym : A.IsSymm := by
      apply Matrix.IsSymm.ext; intro r t
      simp only [A, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [mul_comm (w t) (w r)]
      congr 1
      by_cases h : r = t <;> simp [h, eq_comm]
    have hAquad (v : J → ℝ) :
        v ⬝ᵥ (A *ᵥ v) = (∑ k : J, d_vec k * v k ^ 2) + (w ⬝ᵥ v) ^ 2 / ellS s := by
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      · rw [dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mulVec, dotProduct, Finset.sum_eq_single k]
        · simp; ring
        · intro r _ hrk; simp [Ne.symm hrk]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      · have hvw : v ⬝ᵥ (Matrix.vecMulVec w w *ᵥ v) = (w ⬝ᵥ v) ^ 2 := by
          simp only [dotProduct, mulVec, Matrix.vecMulVec_apply]
          have h1 (k : J) : ∑ r : J, w k * w r * v r = w k * (w ⬝ᵥ v) := by
            rw [dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
          simp_rw [h1]
          have h2 : ∑ k : J, v k * (w k * (w ⬝ᵥ v)) = (w ⬝ᵥ v) * (w ⬝ᵥ v) := by
            rw [dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [h2, sq]; rfl
        rw [hvw]; ring
    have hApsd (v : J → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      rw [hAquad]
      exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hd_pos k).le (sq_nonneg _))
        (div_nonneg (sq_nonneg _) hℓp.le)
    have hAle (v : J → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤
        let Pi_ := 1 + ellS s ^ 2
        let D := 1 + ellS s ^ 2 / (2 * Pi_)
        let g := 1 / (Pi_ * (1 + D)) + 1 / (D + s * z0)
        v ⬝ᵥ ((1 - C + Matrix.diagonal (fun k => g * bVal C k)) *ᵥ v) := by
      dsimp only
      have hg_eq : 1 / ((1 + ellS s ^ 2) * (1 + (1 + ellS s ^ 2 / (2 * (1 + ellS s ^ 2))))) +
          1 / (1 + ellS s ^ 2 / (2 * (1 + ellS s ^ 2)) + s * z0) = gS s := rfl
      rw [hg_eq, hAquad]
      have hschur := schur_one_quad hsN_sym hsN_diag hℓp hsN_norm i v
      have h1C : v ⬝ᵥ ((1 - C + Matrix.diagonal (fun k => gS s * bVal C k)) *ᵥ v) =
          (1 - ellS s) * (v ⬝ᵥ v) + v ⬝ᵥ ((ellS s • (1 : Matrix J J ℝ) - C) *ᵥ v) +
          ∑ k : J, gS s * bVal C k * v k ^ 2 := by
        rw [add_mulVec, dotProduct_add, sub_mulVec, one_mulVec, dotProduct_sub,
          sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hdiag : v ⬝ᵥ (Matrix.diagonal (fun k => gS s * bVal C k) *ᵥ v) =
            ∑ k : J, gS s * bVal C k * v k ^ 2 := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mulVec, dotProduct, Finset.sum_eq_single k]
          · simp; ring
          · intro r _ hrk; simp [Ne.symm hrk]
          · intro hm; exact absurd (Finset.mem_univ k) hm
        rw [hdiag]; ring
      have hd_sum : ∑ k : J, d_vec k * v k ^ 2 =
          (1 - ellS s) * (v ⬝ᵥ v) + ∑ k : J, gS s * bVal C k * v k ^ 2 := by
        dsimp only [d_vec]
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1
        unfold dotProduct; exact Finset.sum_congr rfl fun k _ => sq (v k)
      rw [h1C, hd_sum]; linarith only [hschur]
    have hwy_eq : w ⬝ᵥ y_vec = J0 := by
      change ∑ k : J, w k * (w k / d_vec k / (1 + L / ellS s)) =
        (∑ k : J, w k ^ 2 / d_vec k) / (1 + L / ellS s)
      rw [Finset.sum_div (s := Finset.univ) (f := fun k : J => w k ^ 2 / d_vec k) (a := 1 + L / ellS s)]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hAy : A *ᵥ y_vec = w := by
      ext k
      rw [add_mulVec, Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      have h1 : (Matrix.diagonal d_vec *ᵥ y_vec) k = w k / (1 + L / ellS s) := by
        rw [mulVec, dotProduct, Finset.sum_eq_single k]
        · simp only [Matrix.diagonal_apply, ite_true, y_vec]
          field_simp [(hd_pos k).ne', (show 1 + L / ellS s ≠ 0 by positivity)]
        · intro r _ hrk; simp [Ne.symm hrk]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      have h2 : (Matrix.vecMulVec w w *ᵥ y_vec) k = w k * J0 := by
        rw [← hwy_eq, mulVec, dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [Matrix.vecMulVec_apply]; ring
      rw [h1, h2]
      dsimp only [J0]
      field_simp [hℓp.ne', (show 1 + L / ellS s ≠ 0 by positivity)]
    -- Apply (aA.9)!
    have hwalks := walks_quad_bound hC_sym hC_nn hC_diag hℓ0 hC_norm hℓ1 hC_z
      (mul_nonneg hs0.le (by unfold z0; norm_num)) (fun k => hsN_nn i k.val)
      hAsym hApsd hAle hAy
    dsimp only at hwalks
    have hJ_le : quadJ ≤ J0 - sigmaS s * (s ^ 4 * ∑ k : J, p i k.val * (e k.val - p i k.val)) := by
      rw [hwy_eq] at hwalks
      have hsum_b : ∑ k : J, w k ^ 2 * bVal C k = s ^ 4 * ∑ k : J, p i k.val * (e k.val - p i k.val) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hbVal_eq k]; dsimp only [w, p]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsum_b] at hwalks
      exact hwalks
    -- Bound J0 ≤ (ellS s)^2, hence 1 + J0 ≤ piS s
    have hL_le : L ≤ ellS s ^ 2 / (1 - ellS s) := by
      have hsum_w : ∑ k : J, w k ^ 2 ≤ ellS s ^ 2 := by
        have hrow := row_energy_le hsN_sym i
        have hsplit : ∑ k : Fin b, (s • N) i k ^ 2 = ∑ k : J, w k ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hsN_diag i, zero_pow (by norm_num), zero_add]
          exact Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
            (fun k => by simp [Finset.mem_erase]) _
        have h2 : ‖s • N‖ ^ 2 ≤ ellS s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsN_norm 2
        linarith
      have hle_each : L ≤ (∑ k : J, w k ^ 2) / (1 - ellS s) := by
        dsimp only [L]; rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_left (sq_nonneg _) h1ℓ ?_
        dsimp only [d_vec]; unfold bVal
        have hgb : 0 ≤ gS s * ∑ r : J, C k r ^ 2 :=
          mul_nonneg (gS_pos hs0.le).le (Finset.sum_nonneg fun r _ => sq_nonneg (C k r))
        linarith only [hgb]
      exact hle_each.trans (div_le_div_of_nonneg_right hsum_w h1ℓ.le)
    have hJ0_le : J0 ≤ ellS s ^ 2 := by
      dsimp only [J0]
      rw [div_le_iff₀ (by positivity)]
      have h1 : L * (1 - ellS s) ≤ ellS s ^ 2 := (le_div_iff₀ h1ℓ).mp hL_le
      have h2 : ellS s ^ 2 * (1 + L / ellS s) = ellS s ^ 2 + ellS s * L := by
        field_simp [hℓp.ne']
      linarith only [h1, h2]
    -- Moving probability bound: quadJ / (1 + quadJ) ≤ J0 / (1 + J0) - Δ / (piS s)^2
    let Δ := sigmaS s * (s ^ 4 * ∑ k : J, p i k.val * (e k.val - p i k.val))
    have hΔ_nn : 0 ≤ Δ := by
      dsimp only [Δ, sigmaS]
      have := piS_pos s; have := dS_pos s
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hy_nn k)))
    have hJ0_nn : 0 ≤ J0 := div_nonneg hL_nn (by positivity)
    have hprob_step : quadJ / (1 + quadJ) ≤ J0 / (1 + J0) - Δ / piS s ^ 2 := by
      have hdiff : J0 / (1 + J0) - quadJ / (1 + quadJ) = (J0 - quadJ) / ((1 + J0) * (1 + quadJ)) := by
        field_simp [(show 1 + J0 ≠ 0 by linarith only [hJ0_nn]),
          (show 1 + quadJ ≠ 0 by linarith only [hquadJ_nn])]; ring
      have hden_le : (1 + J0) * (1 + quadJ) ≤ piS s ^ 2 := by
        have h1 : 1 + J0 ≤ piS s := by unfold piS; linarith only [hJ0_le]
        have h2 : 1 + quadJ ≤ piS s := by unfold piS; linarith only [hJ_le, hΔ_nn, hJ0_le]
        nlinarith only [h1, h2, hJ0_nn, hquadJ_nn, piS_pos s]
      have hfrac : Δ / piS s ^ 2 ≤ (J0 - quadJ) / ((1 + J0) * (1 + quadJ)) :=
        (div_le_div_of_nonneg_right (by linarith only [hJ_le]) (sq_nonneg _)).trans
          (div_le_div_of_nonneg_left (by linarith only [hJ_le, hΔ_nn]) (by positivity) hden_le)
      linarith only [hdiff, hfrac]
    -- Express J0 / (1 + J0) in terms of V_i
    let V := ∑ k : J, p i k.val / (1 + aS s * (e k.val - p i k.val))
    have hL_eq_V : L = (s ^ 2 / (1 - ellS s)) * V := by
      dsimp only [L, V]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [d_vec, w, p, aS]
      rw [hbVal_eq k]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hden1 : 1 - ellS s + gS s * (s ^ 2 * (e k.val - p i k.val)) ≠ 0 := by
        have := gS_pos hs0.le; have := hy_nn k; positivity
      have hden2 : 1 + s ^ 2 * gS s / (1 - ellS s) * (e k.val - p i k.val) ≠ 0 := by
        have := gS_pos hs0.le; have := hy_nn k; positivity
      field_simp [h1ℓ.ne', hden1, hden2]; ring
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ =>
      div_nonneg (sq_nonneg _) (by have := gS_pos hs0.le; have := hy_nn k; unfold aS; positivity)
    have hJ0_frac : J0 / (1 + J0) = (s ^ 2 / (1 - ellS s)) * (V / (1 + cS s * V)) := by
      dsimp only [J0]
      rw [hL_eq_V]
      have hcs : cS s = (s ^ 2 / (1 - ellS s)) * (1 / ellS s + 1) := by
        unfold cS ellS; field_simp [hs0.ne', h1ℓ.ne', (show mu0 ≠ 0 by unfold mu0; norm_num)]
      rw [hcs]
      have h1 : 1 + (s ^ 2 / (1 - ellS s)) * V / ellS s ≠ 0 := by positivity
      have h2 : 1 + (s ^ 2 / (1 - ellS s)) * V / (1 + (s ^ 2 / (1 - ellS s)) * V / ellS s) ≠ 0 := by positivity
      have h3 : 1 + s ^ 2 / (1 - ellS s) * (1 / ellS s + 1) * V ≠ 0 := by positivity
      field_simp [hℓp.ne', h1ℓ.ne', h1, h2, h3]; ring
    -- Replace aS s by a_lo and cS s by c_lo
    let Vlo := ∑ k : J, p i k.val / (1 + a_lo * (e k.val - p i k.val))
    have hV_le : V ≤ Vlo := Finset.sum_le_sum fun k _ =>
      div_le_div_of_nonneg_left (sq_nonneg _)
        (by have := mul_nonneg ha_nn (hy_nn k); linarith only [this])
        (by have := mul_le_mul_of_nonneg_right ha_le (hy_nn k); linarith only [this])
    have hVlo_nn : 0 ≤ Vlo := hV_nn.trans hV_le
    have hV_frac_le : V / (1 + cS s * V) ≤ Vlo / (1 + c_lo * Vlo) := by
      have h1cV : 0 < 1 + c_lo * V := by have := mul_nonneg hc_nn hV_nn; linarith only [this]
      have h1cVlo : 0 < 1 + c_lo * Vlo := by have := mul_nonneg hc_nn hVlo_nn; linarith only [this]
      have h1 : V / (1 + cS s * V) ≤ V / (1 + c_lo * V) :=
        div_le_div_of_nonneg_left hV_nn h1cV
          (by have := mul_le_mul_of_nonneg_right hc_le hV_nn; linarith only [this])
      have h2 : V / (1 + c_lo * V) ≤ Vlo / (1 + c_lo * Vlo) := by
        rw [div_le_div_iff₀ h1cV h1cVlo]
        nlinarith only [hV_le, hc_nn, hV_nn]
      exact h1.trans h2
    -- Complete the square: Vlo / (1 + c_lo * Vlo) ≤ bfn i ^ 2 * Vlo + sec i * e i
    have hsq_bound : Vlo / (1 + c_lo * Vlo) ≤ bfn i ^ 2 * Vlo + sec i * e i := by
      by_cases hc0 : c_lo = 0
      · have hb1 : bfn i = 1 := hbfn0 hc0 i
        simp [hc0, hb1, sec]
      by_cases he0 : e i = 0
      · have hp0 (k : J) : p i k.val = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (N i r)).mp he0 k.val (Finset.mem_univ _)
        have hV0 : Vlo = 0 := Finset.sum_eq_zero fun k _ => by simp [hp0 k]
        simp [hV0, he0]
      have hcp : 0 < c_lo := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      have hep : 0 < e i := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm he0)
      have hsec : sec i * e i = (1 - bfn i) ^ 2 / c_lo := by
        dsimp only [sec]
        rw [ite_eq_right (by tauto)]
        field_simp [hcp.ne', hep.ne']
      rw [hsec, div_le_iff₀ (by positivity)]
      have hmul : c_lo * ((bfn i ^ 2 * Vlo + (1 - bfn i) ^ 2 / c_lo) * (1 + c_lo * Vlo) - Vlo) =
          (bfn i * (1 + c_lo * Vlo) - 1) ^ 2 := by
        field_simp [hcp.ne']; ring
      have hnn : 0 ≤ c_lo * ((bfn i ^ 2 * Vlo + (1 - bfn i) ^ 2 / c_lo) * (1 + c_lo * Vlo) - Vlo) := by
        rw [hmul]; exact sq_nonneg _
      have hge := nonneg_of_mul_nonneg_right hnn hcp
      linarith only [hge]
    -- Distribute over j ∈ univ.erase i and divide by s > 0
    have he_sum : ∑ k : J, p i k.val = e i := by
      have h1 : e i = p i i + ∑ k ∈ Finset.univ.erase i, p i k :=
        (Finset.add_sum_erase Finset.univ (fun k => p i k) (Finset.mem_univ i)).symm
      have h2 : p i i = 0 := by simp [p, hd i]
      have h3 : ∑ k ∈ Finset.univ.erase i, p i k = ∑ k : J, p i k.val :=
        Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
          (fun k => by simp [Finset.mem_erase]) (fun k => p i k)
      linarith only [h1, h2, h3]
    have hcombine : (quadJ / (1 + quadJ)) / s ≤
        ∑ k : J, p i k.val *
          ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e k.val - p i k.val)) + sec i) -
            (sigmaS s / piS s ^ 2) * s ^ 3 * (e k.val - p i k.val)) := by
      have h1 : quadJ / (1 + quadJ) ≤
          (s ^ 2 / (1 - ellS s)) * (bfn i ^ 2 * Vlo + sec i * e i) - Δ / piS s ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hV_frac_le.trans hsq_bound) (by positivity : 0 ≤ s ^ 2 / (1 - ellS s))
        linarith only [hprob_step, hJ0_frac, hmul]
      have hdiv := div_le_div_of_nonneg_right h1 hs0.le
      refine hdiv.trans_eq ?_
      have hterm1 : (s ^ 2 / (1 - ellS s)) * (bfn i ^ 2 * Vlo + sec i * e i) / s =
          ∑ k : J, p i k.val * ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e k.val - p i k.val)) + sec i)) := by
        dsimp only [Vlo]
        rw [← he_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by field_simp [hs0.ne', h1ℓ.ne']
      have hterm2 : (Δ / piS s ^ 2) / s =
          ∑ k : J, p i k.val * ((sigmaS s / piS s ^ 2) * s ^ 3 * (e k.val - p i k.val)) := by
        dsimp only [Δ]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by field_simp [hs0.ne', (piS_pos s).ne']
      rw [sub_div, hterm1, hterm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine hcombine.trans_eq ?_
    exact (Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
      (fun k => by simp [Finset.mem_erase])
      (fun j => p i j * ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) -
        (sigmaS s / piS s ^ 2) * s ^ 3 * (e j - p i j)))).symm
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => hsite i

/-- Exact cell-level integration via `monotoneOn_of_deriv_nonneg` (zero `intervalIntegral`). -/
theorem cell_log_perm_le {b : ℕ} {N : Matrix (Fin b) (Fin b) ℝ}
    (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j) (hd : ∀ i, N i i = 0)
    (hN : ‖N‖ ≤ mu0) (hz : ∀ i j, N i j ≤ z0)
    {l h a_lo c_lo w_hi r_lo : ℝ}
    (hl0 : 0 ≤ l) (hlh : l < h) (hh1 : h ≤ 1)
    (ha_nn : 0 ≤ a_lo) (ha_bd : a_lo ≤ l ^ 2 * gS h / (1 - ellS l))
    (hc_nn : 0 ≤ c_lo) (hc_bd : c_lo ≤ cS l)
    (hw_bd : (Real.log ((1 - ellS l) / (1 - ellS h)) - mu0 * (h - l)) / mu0 ^ 2 ≤ w_hi)
    (hr_bd : r_lo ≤ (h ^ 4 - l ^ 4) / 4 * (sigmaS h / piS h ^ 2))
    (bfn : Fin b → ℝ) (hbfn0 : c_lo = 0 → ∀ i, bfn i = 1) :
    let e (i : Fin b) := ∑ r : Fin b, N i r ^ 2
    let p (i j : Fin b) := N i j ^ 2
    let sec (i : Fin b) := if c_lo = 0 ∨ e i = 0 then 0 else (1 - bfn i) ^ 2 / (c_lo * e i)
    Real.log ((1 + h • N).permanent) - Real.log ((1 + l • N).permanent) ≤
      ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
        (w_hi * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) - r_lo * (e j - p i j)) := by
  intro e p sec
  let Cpos : ℝ := ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i,
    p i j * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i)
  let Cneg : ℝ := ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i,
    p i j * (e j - p i j)
  have hy_nn (i j : Fin b) : 0 ≤ e j - p i j := by
    dsimp only [e, p]; rw [hs.apply j i]
    exact sub_nonneg.mpr (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hCpos_nn : 0 ≤ Cpos := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (add_nonneg (div_nonneg (sq_nonneg _) (by have := hy_nn i j; nlinarith))
      (by
        dsimp only [sec]; split_ifs with h0
        · exact le_rfl
        · push Not at h0
          exact div_nonneg (sq_nonneg _) (mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  have hCneg_nn : 0 ≤ Cneg := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (hy_nn i j)
  let F1 (s : ℝ) : ℝ := (-Real.log (1 - ellS s) - ellS s) / mu0 ^ 2
  let F2 (s : ℝ) : ℝ := s ^ 4 / 4
  let reb := sigmaS h / piS h ^ 2
  let ψ (s : ℝ) : ℝ := Cpos * F1 s - Cneg * reb * F2 s - Real.log ((1 + s • N).permanent)
  have hZ_pos (s : ℝ) (hs0 : 0 ≤ s) : 0 < (1 + s • N).permanent := by
    rw [← permSub_univ]
    exact permSub_pos (fun i j => mul_nonneg hs0 (hn i j)) (fun i => by simp [hd i]) _
  have hderiv {s : ℝ} (hsl : l < s) (hsh : s < h) :
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt ψ d s := by
    have hs0 : 0 < s := hl0.trans_lt hsl
    have hs1 : s ≤ 1 := hsh.le.trans hh1
    have h1ℓ : 0 < 1 - ellS s := sub_pos.mpr (ellS_lt_one hs1)
    have hF1 : HasDerivAt F1 (s / (1 - ellS s)) s := by
      unfold F1 ellS
      have hlin : HasDerivAt (fun t : ℝ => 1 - t * mu0) (0 - 1 * mu0) s :=
        (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).mul_const mu0)
      have hlog : HasDerivAt (fun t : ℝ => -Real.log (1 - t * mu0)) (-((0 - 1 * mu0) / (1 - s * mu0))) s :=
        (hlin.log h1ℓ.ne').fun_neg
      have hsub : HasDerivAt (fun t : ℝ => -Real.log (1 - t * mu0) - t * mu0)
          (-((0 - 1 * mu0) / (1 - s * mu0)) - 1 * mu0) s :=
        hlog.fun_sub ((hasDerivAt_id s).mul_const mu0)
      have hdiv := hsub.div_const (mu0 ^ 2)
      have hval : (-((0 - 1 * mu0) / (1 - s * mu0)) - 1 * mu0) / mu0 ^ 2 = s / (1 - s * mu0) := by
        have hmu : mu0 ≠ 0 := by unfold mu0; norm_num
        have h1ℓ' : 1 - s * mu0 ≠ 0 := h1ℓ.ne'
        rw [div_eq_div_iff (pow_ne_zero 2 hmu) h1ℓ', sub_mul, neg_mul, div_mul_cancel₀ _ h1ℓ']
        ring
      rw [hval] at hdiv
      exact hdiv
    have hF2 : HasDerivAt F2 (s ^ 3) s := by
      unfold F2
      simpa using ((hasDerivAt_pow 4 s).div_const 4)
    obtain ⟨dZ, hdZ, hdZ_le⟩ := deriv_log_perm_le hs hn hd hN hz hs0 hs1 ha_nn
      (ha_bd.trans (aS_lower hl0 hsl.le hsh.le hh1)) hc_nn (hc_bd.trans (cS_mono hl0 hsl.le hs1))
      bfn hbfn0
    refine ⟨Cpos * (s / (1 - ellS s)) - Cneg * reb * s ^ 3 - dZ, ?_,
      ((hF1.const_mul Cpos).sub ((hF2.const_mul (Cneg * reb)))).sub hdZ⟩
    have hreb_le : reb ≤ sigmaS s / piS s ^ 2 := sigma_div_piSq_anti hs0.le hsh.le
    have hexpand : Cpos * (s / (1 - ellS s)) - Cneg * reb * s ^ 3 =
        ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
          ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) -
            reb * s ^ 3 * (e j - p i j)) := by
      dsimp only [Cpos, Cneg]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcmp :
        ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
          ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) -
            (sigmaS s / piS s ^ 2) * s ^ 3 * (e j - p i j)) ≤
        ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
          ((s / (1 - ellS s)) * (bfn i ^ 2 / (1 + a_lo * (e j - p i j)) + sec i) -
            reb * s ^ 3 * (e j - p i j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hterm : reb * s ^ 3 * (e j - p i j) ≤ (sigmaS s / piS s ^ 2) * s ^ 3 * (e j - p i j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hreb_le (pow_nonneg hs0.le 3)) (hy_nn i j)
      linarith
    linarith
  have hcont_perm : Continuous (fun s : ℝ => (1 + s • N).permanent) := by
    have h1 : (fun s : ℝ => (1 + s • N).permanent) =
        fun s : ℝ => ∑ g : Perm (Fin b), ∏ i : Fin b,
          ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + s * N i (g i)) := by
      funext s; rw [perm_rows]
      exact Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => by simp
    rw [h1]
    have hsum_c : ∀ S : Finset (Perm (Fin b)), Continuous (fun s : ℝ =>
        ∑ g ∈ S, ∏ i : Fin b, ((1 : Matrix (Fin b) (Fin b) ℝ) i (g i) + s * N i (g i))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine Continuous.add ?_ ih
        have hprod_c : ∀ T : Finset (Fin b), Continuous (fun s : ℝ =>
            ∏ i ∈ T, ((1 : Matrix (Fin b) (Fin b) ℝ) i (a i) + s * N i (a i))) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert x T hx ihT =>
            simp_rw [Finset.prod_insert hx]
            exact (continuous_const.add (continuous_id.mul continuous_const)).mul ihT
        exact hprod_c Finset.univ
    exact hsum_c Finset.univ
  have hcont_ψ : ContinuousOn ψ (Icc l h) := by
    intro s hsI
    have h1ℓ : 0 < 1 - ellS s := sub_pos.mpr (ellS_lt_one (hsI.2.trans hh1))
    have hZ : 0 < (1 + s • N).permanent := hZ_pos s (hl0.trans hsI.1)
    have hF1c : ContinuousAt F1 s := by
      unfold F1 ellS
      exact ((((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.log h1ℓ.ne').neg).sub
        (continuous_id.mul continuous_const).continuousAt).div_const _
    have hF2c : ContinuousAt F2 s := ((continuous_pow 4).div_const 4).continuousAt
    have hlogZ : ContinuousAt (fun t : ℝ => Real.log ((1 + t • N).permanent)) s :=
      hcont_perm.continuousAt.log hZ.ne'
    exact (((hF1c.const_mul Cpos).sub (hF2c.const_mul (Cneg * reb))).sub hlogZ).continuousWithinAt
  have hdiff_ψ : DifferentiableOn ℝ ψ (interior (Icc l h)) := by
    rw [interior_Icc]
    intro s hsI
    obtain ⟨_, _, hds⟩ := hderiv hsI.1 hsI.2
    exact hds.differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc l h) hcont_ψ hdiff_ψ fun s hsI => by
    rw [interior_Icc] at hsI
    obtain ⟨d, hd0, hds⟩ := hderiv hsI.1 hsI.2
    rw [hds.deriv]; exact hd0
  have hψlh := hmono (left_mem_Icc.mpr hlh.le) (right_mem_Icc.mpr hlh.le) hlh.le
  have hF1_diff : F1 h - F1 l = (Real.log ((1 - ellS l) / (1 - ellS h)) - mu0 * (h - l)) / mu0 ^ 2 := by
    unfold F1
    have h1l : 0 < 1 - ellS l := sub_pos.mpr (ellS_lt_one (hlh.le.trans hh1))
    have h1h : 0 < 1 - ellS h := sub_pos.mpr (ellS_lt_one hh1)
    rw [Real.log_div h1l.ne' h1h.ne']
    unfold ellS; ring
  have hF2_diff : F2 h - F2 l = (h ^ 4 - l ^ 4) / 4 := by unfold F2; ring
  have hstep_le : Real.log ((1 + h • N).permanent) - Real.log ((1 + l • N).permanent) ≤
      Cpos * w_hi - Cneg * r_lo := by
    have h1 : Real.log ((1 + h • N).permanent) - Real.log ((1 + l • N).permanent) ≤
        Cpos * (F1 h - F1 l) - Cneg * (reb * (F2 h - F2 l)) := by
      dsimp only [ψ] at hψlh; linarith
    have h2 : Cpos * (F1 h - F1 l) ≤ Cpos * w_hi := by
      rw [hF1_diff]; exact mul_le_mul_of_nonneg_left hw_bd hCpos_nn
    have h3 : Cneg * r_lo ≤ Cneg * (reb * (F2 h - F2 l)) := by
      rw [hF2_diff, mul_comm reb]; exact mul_le_mul_of_nonneg_left hr_bd hCneg_nn
    linarith
  refine hstep_le.trans_eq ?_
  dsimp only [Cpos, Cneg]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Certified time cell data for `[l, h] ⊆ [0, 1]`. -/
structure TimeCell where
  l : ℝ
  h : ℝ
  a_lo : ℝ
  c_lo : ℝ
  w_hi : ℝ
  r_lo : ℝ

def TimeCell.Valid (tc : TimeCell) : Prop :=
  0 ≤ tc.l ∧ tc.l < tc.h ∧ tc.h ≤ 1 ∧
  0 ≤ tc.a_lo ∧ tc.a_lo ≤ tc.l ^ 2 * gS tc.h / (1 - ellS tc.l) ∧
  0 ≤ tc.c_lo ∧ tc.c_lo ≤ cS tc.l ∧
  (Real.log ((1 - ellS tc.l) / (1 - ellS tc.h)) - mu0 * (tc.h - tc.l)) / mu0 ^ 2 ≤ tc.w_hi ∧
  tc.r_lo ≤ (tc.h ^ 4 - tc.l ^ 4) / 4 * (sigmaS tc.h / piS tc.h ^ 2)

/-- Optimal `b` value at energy `E` on a time cell `(a, c)`. -/
def optB (a c E : ℝ) : ℝ := (1 + a * E) / (1 + (a + c) * E)

/-- Second-term value `(1 - b)^2 / (c * E)` at optimal `b`, using continuous extension `0` at `c = 0` or `E = 0`. -/
def optSec (a c E : ℝ) : ℝ :=
  if c = 0 ∨ E = 0 then 0 else (1 - optB a c E) ^ 2 / (c * E)

theorem optSec_eq {a c E : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hE : 0 ≤ E) :
    optSec a c E = c * E / (1 + (a + c) * E) ^ 2 := by
  unfold optSec optB
  by_cases h : c = 0 ∨ E = 0
  · rw [ite_eq_left h]; rcases h with rfl | rfl <;> simp
  · rw [ite_eq_right h]
    push Not at h
    have hden : 1 + (a + c) * E ≠ 0 := by nlinarith
    field_simp [h.1, h.2, hden]; ring

/-- On any mesh rectangle `[E₀, E₁] × [y₀, y₁]`, choosing linearly interpolated `b` yields an upper bound
bounded by the bilinear interpolation of the 4 corner values of a time cell! -/
theorem timeCell_bilinear_le {a c E₀ E₁ y₀ y₁ E y : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hE0 : 0 ≤ E₀) (hE01 : E₀ < E₁) (hEl : E₀ ≤ E) (hEr : E ≤ E₁)
    (hy0 : 0 ≤ y₀) (hy01 : y₀ < y₁) (hyl : y₀ ≤ y) (hyr : y ≤ y₁) :
    let α := (E - E₀) / (E₁ - E₀)
    let β := (y - y₀) / (y₁ - y₀)
    let bE := (1 - α) * optB a c E₀ + α * optB a c E₁
    let secE := if c = 0 ∨ E = 0 then 0 else (1 - bE) ^ 2 / (c * E)
    let val (E' y' : ℝ) := optB a c E' ^ 2 / (1 + a * y') + optSec a c E'
    bE ^ 2 / (1 + a * y) + secE ≤
      (1 - α) * ((1 - β) * val E₀ y₀ + β * val E₀ y₁) +
      α * ((1 - β) * val E₁ y₀ + β * val E₁ y₁) := by
  intro α β bE secE val
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
  have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hβ1 : β ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hE_eq : E = (1 - α) * E₀ + α * E₁ := by
    dsimp only [α]; field_simp [(show E₁ - E₀ ≠ 0 by linarith)]; ring
  have hy_eq : y = (1 - β) * y₀ + β * y₁ := by
    dsimp only [β]; field_simp [(show y₁ - y₀ ≠ 0 by linarith)]; ring
  -- Part 1: bE^2 / (1 + a * y)
  have hpart1 : bE ^ 2 / (1 + a * y) ≤
      (1 - α) * ((1 - β) * (optB a c E₀ ^ 2 / (1 + a * y₀)) + β * (optB a c E₀ ^ 2 / (1 + a * y₁))) +
      α * ((1 - β) * (optB a c E₁ ^ 2 / (1 + a * y₀)) + β * (optB a c E₁ ^ 2 / (1 + a * y₁))) := by
    have h1y : 0 < 1 + a * y := by nlinarith
    have h1y0 : 0 < 1 + a * y₀ := by nlinarith
    have h1y1 : 0 < 1 + a * y₁ := by nlinarith
    have hb_conv : bE ^ 2 ≤ (1 - α) * optB a c E₀ ^ 2 + α * optB a c E₁ ^ 2 := by
      dsimp only [bE]
      nlinarith [sq_nonneg (optB a c E₀ - optB a c E₁), mul_nonneg (sub_nonneg.mpr hα1) hα0]
    have hinv_conv : 1 / (1 + a * y) ≤ (1 - β) * (1 / (1 + a * y₀)) + β * (1 / (1 + a * y₁)) := by
      have h := sq_div_convex (u₀ := 1) (u₁ := 1) h1y0 h1y1 hβ0 hβ1
      have hden : (1 - β) * (1 + a * y₀) + β * (1 + a * y₁) = 1 + a * y := by rw [hy_eq]; ring
      simpa [hden] using h
    have hstep1 : bE ^ 2 / (1 + a * y) ≤
        ((1 - α) * optB a c E₀ ^ 2 + α * optB a c E₁ ^ 2) * (1 / (1 + a * y)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hb_conv h1y.le
    have hstep2 : ((1 - α) * optB a c E₀ ^ 2 + α * optB a c E₁ ^ 2) * (1 / (1 + a * y)) ≤
        ((1 - α) * optB a c E₀ ^ 2 + α * optB a c E₁ ^ 2) *
          ((1 - β) * (1 / (1 + a * y₀)) + β * (1 / (1 + a * y₁))) :=
      mul_le_mul_of_nonneg_left hinv_conv
        (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hα0 (sq_nonneg _)))
    exact (hstep1.trans hstep2).trans_eq (by ring)
  -- Part 2: secE ≤ (1 - α) * optSec a c E₀ + α * optSec a c E₁
  have hpart2 : secE ≤ (1 - α) * optSec a c E₀ + α * optSec a c E₁ := by
    by_cases hc0 : c = 0
    · simp [secE, optSec, hc0]
    have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    by_cases hE_zero : E = 0
    · have hE0_z : E₀ = 0 := by linarith
      have hα_z : α = 0 := by dsimp only [α]; rw [hE_zero, hE0_z, sub_self, zero_div]
      simp [secE, optSec, hE_zero, hE0_z, hα_z]
    have hEp : 0 < E := lt_of_le_of_ne (hE0.trans hEl) (Ne.symm hE_zero)
    have hE1p : 0 < E₁ := hEp.trans_le hEr
    have h1b : 1 - bE = (1 - α) * (1 - optB a c E₀) + α * (1 - optB a c E₁) := by
      dsimp only [bE]; ring
    dsimp only [secE]
    rw [ite_eq_right (by tauto)]
    rcases hE0.eq_or_lt with rfl | hE0p
    · -- E₀ = 0: optB a c 0 = 1, so 1 - bE = α * (1 - optB a c E₁) and E = α * E₁
      have hb0 : optB a c 0 = 1 := by simp [optB]
      have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
      have hsec0 : optSec a c 0 = 0 := by simp [optSec]
      have hsec1 : optSec a c E₁ = (1 - optB a c E₁) ^ 2 / (c * E₁) := by
        unfold optSec; rw [ite_eq_right (by push Not; exact ⟨hc0, hE1p.ne'⟩)]
      rw [h1b, hb0, sub_self, mul_zero, zero_add, hE_eq, mul_zero, zero_add, hsec0, mul_zero,
        zero_add, hsec1]
      exact le_of_eq (by field_simp [hα_pos.ne', hcp.ne', hE1p.ne'])
    · -- E₀ > 0: apply sq_div_convex!
      have hsec0 : optSec a c E₀ = (1 - optB a c E₀) ^ 2 / (c * E₀) := by
        unfold optSec; rw [ite_eq_right (by push Not; exact ⟨hc0, hE0p.ne'⟩)]
      have hsec1 : optSec a c E₁ = (1 - optB a c E₁) ^ 2 / (c * E₁) := by
        unfold optSec; rw [ite_eq_right (by push Not; exact ⟨hc0, hE1p.ne'⟩)]
      rw [hsec0, hsec1, h1b]
      have hden : (1 - α) * (c * E₀) + α * (c * E₁) = c * E := by rw [hE_eq]; ring
      rw [← hden]
      exact sq_div_convex (mul_pos hcp hE0p) (mul_pos hcp hE1p) hα0 hα1
  have hrhs_split :
      (1 - α) * ((1 - β) * val E₀ y₀ + β * val E₀ y₁) +
      α * ((1 - β) * val E₁ y₀ + β * val E₁ y₁) =
      ((1 - α) * ((1 - β) * (optB a c E₀ ^ 2 / (1 + a * y₀)) + β * (optB a c E₀ ^ 2 / (1 + a * y₁))) +
       α * ((1 - β) * (optB a c E₁ ^ 2 / (1 + a * y₀)) + β * (optB a c E₁ ^ 2 / (1 + a * y₁)))) +
      ((1 - α) * optSec a c E₀ + α * optSec a c E₁) := by
    dsimp only [val]; ring
  linarith

/-- Value of bilinear interpolation of `Utab` at `(E, y)` inside mesh cell `(i, j)`. -/
def bilinEval {K : ℕ} (mesh : Fin (K + 1) → ℝ) (Utab : Fin (K + 1) → Fin (K + 1) → ℝ)
    (i j : Fin K) (E y : ℝ) : ℝ :=
  let E₀ := mesh i.castSucc
  let E₁ := mesh i.succ
  let y₀ := mesh j.castSucc
  let y₁ := mesh j.succ
  let α := (E - E₀) / (E₁ - E₀)
  let β := (y - y₀) / (y₁ - y₀)
  (1 - α) * ((1 - β) * Utab i.castSucc j.castSucc + β * Utab i.castSucc j.succ) +
  α * ((1 - β) * Utab i.succ j.castSucc + β * Utab i.succ j.succ)

/-- Master discretized (aA.10) upper bound: given `M` certified time cells covering `[0, 1]`
and a valid `(K+1) × (K+1)` upper table `Utab` on an increasing energy mesh covering `[0, 0.49]`,
`log ((1 + N).permanent)` is bounded by the sum over edges of `p * (U(e_i, y_j) + U(e_j, y_i))`! -/
theorem return_table_bound {b M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {N : Matrix (Fin b) (Fin b) ℝ}
    (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j) (hd : ∀ i, N i i = 0)
    (hN : ‖N‖ ≤ mu0) (hz : ∀ i j, N i j ≤ z0)
    (cells : Fin M → TimeCell)
    (hvalid : ∀ m, (cells m).Valid)
    (hstart : (cells ⟨0, hM⟩).l = 0)
    (hend : (cells ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩).h = 1)
    (hchain : ∀ (m : ℕ) (hm : m + 1 < M), (cells ⟨m + 1, hm⟩).l = (cells ⟨m, by omega⟩).h)
    (mesh : Fin (K + 1) → ℝ)
    (hmesh0 : mesh 0 = 0)
    (hmesh_end : mesh ⟨K, Nat.lt_succ_self K⟩ = 49 / 100)
    (hmesh_inc : ∀ i : Fin K, mesh i.castSucc < mesh i.succ)
    (Utab : Fin (K + 1) → Fin (K + 1) → ℝ)
    (hUtab : ∀ r s : Fin (K + 1),
      (∑ m : Fin M, (cells m).w_hi *
        (optB (cells m).a_lo (cells m).c_lo (mesh r) ^ 2 / (1 + (cells m).a_lo * mesh s) +
          optSec (cells m).a_lo (cells m).c_lo (mesh r))) -
      (∑ m : Fin M, (cells m).r_lo) * mesh s ≤ Utab r s)
    (Ufn : ℝ → ℝ → ℝ)
    (hUfn : ∀ (i j : Fin K) (E y : ℝ),
      mesh i.castSucc ≤ E → E ≤ mesh i.succ →
      mesh j.castSucc ≤ y → y ≤ mesh j.succ →
      bilinEval mesh Utab i j E y ≤ Ufn E y) :
    let e (i : Fin b) := ∑ r : Fin b, N i r ^ 2
    let p (i j : Fin b) := N i j ^ 2
    Real.log ((1 + N).permanent) ≤
      ∑ i : Fin b, ∑ j : Fin b,
        if i < j ∧ 0 < p i j then
          p i j * (Ufn (e i) (e j - p i j) + Ufn (e j) (e i - p i j))
        else 0 := by
  intro e p
  -- Every vertex energy e i lies in [0, 0.49]
  have he_nn (i : Fin b) : 0 ≤ e i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he_le (i : Fin b) : e i ≤ 49 / 100 := by
    have hrow := row_energy_le hs i
    have hsq : ‖N‖ ^ 2 ≤ mu0 ^ 2 := pow_le_pow_left₀ (norm_nonneg N) hN 2
    unfold mu0 at hsq
    dsimp only [e]; linarith
  have hy_nn (i j : Fin b) : 0 ≤ e j - p i j := by
    dsimp only [e, p]; rw [hs.apply j i]
    exact sub_nonneg.mpr (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hy_le (i j : Fin b) : e j - p i j ≤ 49 / 100 := by
    linarith [he_le j, sq_nonneg (N i j)]
  -- Helper: any x ∈ [0, 0.49] falls into some mesh interval [mesh i.castSucc, mesh i.succ]
  have hexists_cell : ∀ x : ℝ, 0 ≤ x → x ≤ 49 / 100 →
      ∃ idx : Fin K, mesh idx.castSucc ≤ x ∧ x ≤ mesh idx.succ := by
    intro x hx0 hx1
    have hmono : ∀ a b' : Fin (K + 1), a ≤ b' → mesh a ≤ mesh b' := by
      have hstep : ∀ n (hn : n < K), mesh ⟨n, by omega⟩ ≤ mesh ⟨n + 1, by omega⟩ :=
        fun n hn => (hmesh_inc ⟨n, hn⟩).le
      intro a b' hab
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
      have hind : ∀ k : ℕ, ∀ (a0 : ℕ) (ha0 : a0 + k < K + 1),
          mesh ⟨a0, by omega⟩ ≤ mesh ⟨a0 + k, ha0⟩ := by
        intro k
        induction k with
        | zero => intro a0 _; exact le_rfl
        | succ k ih =>
          intro a0 ha0
          exact (ih a0 (by omega)).trans (hstep (a0 + k) (by omega))
      have hb_eq : b' = ⟨a.val + k, by omega⟩ := Fin.ext hk
      rw [hb_eq]
      exact hind k a.val (by omega)
    let s := Finset.univ.filter fun i : Fin K => mesh i.castSucc ≤ x
    have h0_mem : (⟨0, hK⟩ : Fin K) ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0eq : (⟨0, hK⟩ : Fin K).castSucc = 0 := rfl
      rw [h0eq, hmesh0]; exact hx0
    let idx := s.max' ⟨⟨0, hK⟩, h0_mem⟩
    refine ⟨idx, (Finset.mem_filter.mp (s.max'_mem _)).2, ?_⟩
    by_cases hlast : idx.val + 1 = K
    · have hsuc : idx.succ = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext hlast
      rw [hsuc, hmesh_end]; exact hx1
    · have hlt : idx.val + 1 < K := by omega
      let next : Fin K := ⟨idx.val + 1, hlt⟩
      have hnot : next ∉ s := fun hm => by
        have hle := s.le_max' next hm
        have : next.val ≤ idx.val := hle
        dsimp only [next] at this; omega
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hcast : next.castSucc = idx.succ := Fin.ext rfl
      rw [← hcast]; exact hnot.le
  -- Choose mesh cell index for every vertex energy e i and every exterior energy e j - p i j
  have hcell_e : ∀ i : Fin b, ∃ idx : Fin K, mesh idx.castSucc ≤ e i ∧ e i ≤ mesh idx.succ :=
    fun i => hexists_cell (e i) (he_nn i) (he_le i)
  let ie (i : Fin b) : Fin K := (hcell_e i).choose
  have hie_l (i : Fin b) : mesh (ie i).castSucc ≤ e i := (hcell_e i).choose_spec.1
  have hie_r (i : Fin b) : e i ≤ mesh (ie i).succ := (hcell_e i).choose_spec.2
  -- For each time cell m, pick linearly interpolated bfn m i on [mesh (ie i).castSucc, mesh (ie i).succ]
  let α (i : Fin b) : ℝ := (e i - mesh (ie i).castSucc) / (mesh (ie i).succ - mesh (ie i).castSucc)
  let bfn (m : Fin M) (i : Fin b) : ℝ :=
    (1 - α i) * optB (cells m).a_lo (cells m).c_lo (mesh (ie i).castSucc) +
    α i * optB (cells m).a_lo (cells m).c_lo (mesh (ie i).succ)
  have hbfn0 (m : Fin M) (hc0 : (cells m).c_lo = 0) (i : Fin b) : bfn m i = 1 := by
    have hopt (E' : ℝ) (hE' : 0 ≤ E') : optB (cells m).a_lo 0 E' = 1 := by
      unfold optB; rw [add_zero]
      exact div_self (by have := (hvalid m).2.2.2.1; nlinarith)
    have hm_nn : ∀ r : Fin (K + 1), 0 ≤ mesh r := by
      intro r
      have hind : ∀ n (hn : n < K + 1), 0 ≤ mesh ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero => intro _; exact hmesh0.ge
        | succ n ih => intro hn; exact (ih (by omega)).trans (hmesh_inc ⟨n, by omega⟩).le
      exact hind r.val r.isLt
    dsimp only [bfn]
    rw [hc0, hopt _ (hm_nn _), hopt _ (hm_nn _)]; ring
  -- Apply cell_log_perm_le to each cell m and telescope!
  have hcell_bd (m : Fin M) :
      Real.log ((1 + (cells m).h • N).permanent) - Real.log ((1 + (cells m).l • N).permanent) ≤
      ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
        ((cells m).w_hi * (bfn m i ^ 2 / (1 + (cells m).a_lo * (e j - p i j)) +
          (if (cells m).c_lo = 0 ∨ e i = 0 then 0
           else (1 - bfn m i) ^ 2 / ((cells m).c_lo * e i))) -
          (cells m).r_lo * (e j - p i j)) := by
    have hv := hvalid m
    exact cell_log_perm_le hs hn hd hN hz hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
      hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2 (bfn m) (hbfn0 m)
  -- Telescope sum over m : Fin M
  have htelescope :
      ∑ m : Fin M, (Real.log ((1 + (cells m).h • N).permanent) -
        Real.log ((1 + (cells m).l • N).permanent)) =
      Real.log ((1 + N).permanent) := by
    have hind : ∀ n (hn : n < M),
        ∑ k ∈ Finset.range (n + 1),
          (if hk : k < M then
            Real.log ((1 + (cells ⟨k, hk⟩).h • N).permanent) -
            Real.log ((1 + (cells ⟨k, hk⟩).l • N).permanent)
          else 0) =
        Real.log ((1 + (cells ⟨n, hn⟩).h • N).permanent) := by
      intro n
      induction n with
      | zero =>
        intro hn
        rw [Finset.range_one, Finset.sum_singleton]
        simp only [hn, dite_true]
        have h0 : (⟨0, hn⟩ : Fin M) = ⟨0, hM⟩ := rfl
        rw [h0, hstart, zero_smul, add_zero, Matrix.permanent_one, Real.log_one, sub_zero]
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [hn, dite_true, hchain n hn]
        ring
    have hsum_fin :
        ∑ m : Fin M, (Real.log ((1 + (cells m).h • N).permanent) -
          Real.log ((1 + (cells m).l • N).permanent)) =
        ∑ k ∈ Finset.range M,
          (if hk : k < M then
            Real.log ((1 + (cells ⟨k, hk⟩).h • N).permanent) -
            Real.log ((1 + (cells ⟨k, hk⟩).l • N).permanent)
          else 0) := by
      refine Finset.sum_bij (fun m _ => m.val) (fun m _ => Finset.mem_range.mpr m.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun m _ => by simp [m.isLt])
    have hM_range : Finset.range M = Finset.range ((M - 1) + 1) := by congr 1; omega
    rw [hsum_fin, hM_range, hind (M - 1) (by omega), hend, one_smul]
  -- Sum hcell_bd over m and swap sums!
  have htotal : Real.log ((1 + N).permanent) ≤
      ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j *
        (∑ m : Fin M,
          ((cells m).w_hi * (bfn m i ^ 2 / (1 + (cells m).a_lo * (e j - p i j)) +
            (if (cells m).c_lo = 0 ∨ e i = 0 then 0
             else (1 - bfn m i) ^ 2 / ((cells m).c_lo * e i))) -
           (cells m).r_lo * (e j - p i j))) := by
    rw [← htelescope]
    have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hcell_bd m
    refine hsum.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  -- Bound each inner sum over m by Ufn (e i) (e j - p i j) via timeCell_bilinear_le + hUtab + hUfn
  have hinner_le (i j : Fin b) :
      (∑ m : Fin M,
        ((cells m).w_hi * (bfn m i ^ 2 / (1 + (cells m).a_lo * (e j - p i j)) +
          (if (cells m).c_lo = 0 ∨ e i = 0 then 0
           else (1 - bfn m i) ^ 2 / ((cells m).c_lo * e i))) -
         (cells m).r_lo * (e j - p i j))) ≤
      Ufn (e i) (e j - p i j) := by
    obtain ⟨jy, hjy_l, hjy_r⟩ := hexists_cell (e j - p i j) (hy_nn i j) (hy_le i j)
    let E₀ := mesh (ie i).castSucc
    let E₁ := mesh (ie i).succ
    let y₀ := mesh jy.castSucc
    let y₁ := mesh jy.succ
    have hm_nn : ∀ r : Fin (K + 1), 0 ≤ mesh r := by
      intro r
      have hind : ∀ n (hn : n < K + 1), 0 ≤ mesh ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero => intro _; exact hmesh0.ge
        | succ n ih => intro hn; exact (ih (by omega)).trans (hmesh_inc ⟨n, by omega⟩).le
      exact hind r.val r.isLt
    let αi := α i
    let βj := (e j - p i j - y₀) / (y₁ - y₀)
    have hα0 : 0 ≤ αi := div_nonneg (by linarith [hie_l i]) (by linarith [hmesh_inc (ie i)])
    have hα1 : αi ≤ 1 := (div_le_one (by linarith [hmesh_inc (ie i)])).mpr (by linarith [hie_r i])
    have hβ0 : 0 ≤ βj := div_nonneg (by linarith) (by linarith [hmesh_inc jy])
    have hβ1 : βj ≤ 1 := (div_le_one (by linarith [hmesh_inc jy])).mpr (by linarith)
    have hy_lin : e j - p i j = (1 - βj) * y₀ + βj * y₁ := by
      dsimp only [βj]; field_simp [(show y₁ - y₀ ≠ 0 by linarith [hmesh_inc jy])]; ring
    have hw_nn (m : Fin M) : 0 ≤ (cells m).w_hi := by
      have hv := hvalid m
      have h1l : 0 < 1 - ellS (cells m).l := sub_pos.mpr (ellS_lt_one (hv.2.1.le.trans hv.2.2.1))
      have h1h : 0 < 1 - ellS (cells m).h := sub_pos.mpr (ellS_lt_one hv.2.2.1)
      -- (1 - ell l)/(1 - ell h) = 1 + mu0*(h - l)/(1 - ell h), so log ≥ mu0*(h-l)/(1 - ell l) ≥ mu0*(h-l)
      have hlog_ge : mu0 * ((cells m).h - (cells m).l) ≤
          Real.log ((1 - ellS (cells m).l) / (1 - ellS (cells m).h)) := by
        let u := mu0 * ((cells m).h - (cells m).l) / (1 - ellS (cells m).h)
        have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by unfold mu0; norm_num) (by linarith [hv.2.1])) h1h.le
        have h1u : 1 + u = (1 - ellS (cells m).l) / (1 - ellS (cells m).h) := by
          dsimp only [u]
          have h1h' : 1 - (cells m).h * mu0 ≠ 0 := h1h.ne'
          unfold ellS
          rw [eq_div_iff h1h', add_mul, div_mul_cancel₀ _ h1h']
          ring
        have hlg : u / (1 + u) ≤ Real.log (1 + u) := by
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 + u by linarith))
          rw [Real.log_inv] at h
          have heq : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [(show 1 + u ≠ 0 by linarith)]; ring
          linarith
        rw [h1u] at hlg
        have hu_div : u / ((1 - ellS (cells m).l) / (1 - ellS (cells m).h)) =
            mu0 * ((cells m).h - (cells m).l) / (1 - ellS (cells m).l) := by
          dsimp only [u]; field_simp [h1l.ne', h1h.ne']
        rw [hu_div] at hlg
        have hge : mu0 * ((cells m).h - (cells m).l) ≤
            mu0 * ((cells m).h - (cells m).l) / (1 - ellS (cells m).l) :=
          le_div_iff₀ h1l |>.mpr (by
            have hℓl : 0 ≤ ellS (cells m).l := mul_nonneg hv.1 (by unfold mu0; norm_num)
            have hmu : (0 : ℝ) < mu0 := by unfold mu0; norm_num
            have hpos : 0 ≤ mu0 * ((cells m).h - (cells m).l) := mul_nonneg hmu.le (by linarith only [hv.2.1])
            nlinarith only [hpos, hℓl])
        linarith
      exact (div_nonneg (by linarith) (sq_nonneg _)).trans hv.2.2.2.2.2.2.2.1
    -- Bound each cell m via timeCell_bilinear_le
    let cellVal (m : Fin M) (r s : Fin (K + 1)) : ℝ :=
      (cells m).w_hi * (optB (cells m).a_lo (cells m).c_lo (mesh r) ^ 2 /
        (1 + (cells m).a_lo * mesh s) + optSec (cells m).a_lo (cells m).c_lo (mesh r)) -
      (cells m).r_lo * mesh s
    have hcell_m (m : Fin M) :
        (cells m).w_hi * (bfn m i ^ 2 / (1 + (cells m).a_lo * (e j - p i j)) +
          (if (cells m).c_lo = 0 ∨ e i = 0 then 0
           else (1 - bfn m i) ^ 2 / ((cells m).c_lo * e i))) -
         (cells m).r_lo * (e j - p i j) ≤
        (1 - αi) * ((1 - βj) * cellVal m (ie i).castSucc jy.castSucc + βj * cellVal m (ie i).castSucc jy.succ) +
        αi * ((1 - βj) * cellVal m (ie i).succ jy.castSucc + βj * cellVal m (ie i).succ jy.succ) := by
      have hv := hvalid m
      have hbl := timeCell_bilinear_le hv.2.2.2.1 hv.2.2.2.2.2.1
        (hm_nn (ie i).castSucc) (hmesh_inc (ie i)) (hie_l i) (hie_r i)
        (hm_nn jy.castSucc) (hmesh_inc jy) hjy_l hjy_r
      have hmul := mul_le_mul_of_nonneg_left hbl (hw_nn m)
      have hlin_r : (cells m).r_lo * (e j - p i j) =
          (1 - αi) * ((1 - βj) * ((cells m).r_lo * y₀) + βj * ((cells m).r_lo * y₁)) +
          αi * ((1 - βj) * ((cells m).r_lo * y₀) + βj * ((cells m).r_lo * y₁)) := by
        rw [hy_lin]; ring
      dsimp only [cellVal, αi, βj, y₀, y₁]
      linarith [hmul, hlin_r]
    have hsum_cells := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hcell_m m
    -- Collapse sum over m into bilinear combination of (∑ m, cellVal m r s) ≤ Utab r s
    have htab_le (r s : Fin (K + 1)) : ∑ m : Fin M, cellVal m r s ≤ Utab r s := by
      have heq : ∑ m : Fin M, cellVal m r s =
          (∑ m : Fin M, (cells m).w_hi *
            (optB (cells m).a_lo (cells m).c_lo (mesh r) ^ 2 / (1 + (cells m).a_lo * mesh s) +
              optSec (cells m).a_lo (cells m).c_lo (mesh r))) -
          (∑ m : Fin M, (cells m).r_lo) * mesh s := by
        dsimp only [cellVal]; rw [Finset.sum_sub_distrib, Finset.sum_mul]
      rw [heq]; exact hUtab r s
    have hcol :
        ∑ m : Fin M,
          ((1 - αi) * ((1 - βj) * cellVal m (ie i).castSucc jy.castSucc + βj * cellVal m (ie i).castSucc jy.succ) +
           αi * ((1 - βj) * cellVal m (ie i).succ jy.castSucc + βj * cellVal m (ie i).succ jy.succ)) ≤
        bilinEval mesh Utab (ie i) jy (e i) (e j - p i j) := by
      have heq :
          ∑ m : Fin M,
            ((1 - αi) * ((1 - βj) * cellVal m (ie i).castSucc jy.castSucc + βj * cellVal m (ie i).castSucc jy.succ) +
             αi * ((1 - βj) * cellVal m (ie i).succ jy.castSucc + βj * cellVal m (ie i).succ jy.succ)) =
          (1 - αi) * ((1 - βj) * (∑ m, cellVal m (ie i).castSucc jy.castSucc) +
            βj * (∑ m, cellVal m (ie i).castSucc jy.succ)) +
          αi * ((1 - βj) * (∑ m, cellVal m (ie i).succ jy.castSucc) +
            βj * (∑ m, cellVal m (ie i).succ jy.succ)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [heq]
      dsimp only [bilinEval]
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (htab_le _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (htab_le _ _) hβ0)) (by linarith))
        (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (htab_le _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (htab_le _ _) hβ0)) hα0)
    exact (hsum_cells.trans hcol).trans (hUfn (ie i) jy (e i) (e j - p i j) (hie_l i) (hie_r i) hjy_l hjy_r)
  -- Final assembly: sum over directed pairs (i, j) = sum over unordered pairs i < j with p i j > 0
  have hdir : Real.log ((1 + N).permanent) ≤
      ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j * Ufn (e i) (e j - p i j) :=
    htotal.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hinner_le i j) (sq_nonneg _))
  refine hdir.trans_eq ?_
  have hfull : ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, p i j * Ufn (e i) (e j - p i j) =
      ∑ i : Fin b, ∑ j : Fin b, p i j * Ufn (e i) (e j - p i j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [p, hd i]
  rw [hfull]
  have htri : ∑ i : Fin b, ∑ j : Fin b, p i j * Ufn (e i) (e j - p i j) =
      (∑ i : Fin b, ∑ j : Fin b, if i < j then p i j * Ufn (e i) (e j - p i j) else 0) +
      (∑ i : Fin b, ∑ j : Fin b, if j < i then p i j * Ufn (e i) (e j - p i j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [p, hd i]
    · simp [h, not_lt.mpr h.le]
  have hswap : ∑ i : Fin b, ∑ j : Fin b, (if j < i then p i j * Ufn (e i) (e j - p i j) else 0) =
      ∑ i : Fin b, ∑ j : Fin b, (if i < j then p i j * Ufn (e j) (e i - p i j) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hp_sym : p j i = p i j := by dsimp only [p]; rw [hs.apply i j]
    rw [hp_sym]
  rw [htri, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j
  · by_cases h2 : 0 < p i j
    · simp only [h1, h2, and_self, ite_true]; ring
    · have hp0 : p i j = 0 := le_antisymm (not_lt.mp h2) (sq_nonneg _)
      simp [h1, hp0]
  · simp [h1]

end ReturnBound

end Low
end Lieb
