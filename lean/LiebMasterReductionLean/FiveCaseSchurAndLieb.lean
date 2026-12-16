module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import LiebMasterReductionLean.FiveCaseBasic

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

/-! ### 1. Schur's Theorem (`d_χ^H(A) ≥ 0`) and Entry Bounds -/

/-- Schur's theorem for arbitrary finite-dimensional complex matrix representations `ρ` of `H ≤ S_n`:
if `A` is Hermitian PSD, then `immanant H (repChar ρ) A` is real and nonnegative. -/
theorem immanant_nonneg_of_rep {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) {d : ℕ}
    (ρ : H →* Matrix (Fin d) (Fin d) ℂ)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (immanant H (repChar ρ) A).im = 0 ∧ 0 ≤ (immanant H (repChar ρ) A).re := by
  classical
  obtain ⟨σ, hU, hχ⟩ := weyl_unitarian_trick ρ
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hA
  have h_im_eq : immanant H (repChar ρ) A = immanant H (repChar σ) A := by
    unfold immanant
    apply Finset.sum_congr rfl
    intro g _
    rw [hχ g]
  rw [h_im_eq]
  -- Exact Frobenius-norm sum identity:
  -- `|H| * immanant H (repChar σ) A = ∑ f : n → n, ∑ a b : Fin d, normSq (∑ h : H, (∏ i, V (f i) (h.1 i)) * (σ h) a b)`
  let S_real : ℝ :=
    ∑ f : n → n, ∑ a : Fin d, ∑ b : Fin d,
      Complex.normSq (∑ h : H, (∏ i : n, V (f i) (h.1 i)) * (σ h) a b)
  have hS_nonneg : 0 ≤ S_real :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h_ident : ((S_real : ℝ) : ℂ) = (Fintype.card H : ℂ) * immanant H (repChar σ) A := by
    -- Expand `(normSq z : ℂ) = starRingEnd ℂ z * z`
    have h1 : ((S_real : ℝ) : ℂ) =
        ∑ f : n → n, ∑ a : Fin d, ∑ b : Fin d,
          (∑ g : H, starRingEnd ℂ ((∏ i : n, V (f i) (g.1 i)) * (σ g) a b)) *
          (∑ h : H, (∏ i : n, V (f i) (h.1 i)) * (σ h) a b) := by
      simp only [S_real, Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro f _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [← Complex.mul_conj, mul_comm, map_sum]
    rw [h1]
    -- Expand product of sums over g, h and bring `∑ g, ∑ h` outside!
    have h2 : ∀ (f : n → n) (a b : Fin d),
        (∑ g : H, starRingEnd ℂ ((∏ i : n, V (f i) (g.1 i)) * (σ g) a b)) *
        (∑ h : H, (∏ i : n, V (f i) (h.1 i)) * (σ h) a b) =
        ∑ g : H, ∑ h : H,
          (∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
          (starRingEnd ℂ ((σ g) a b) * (σ h) a b) := by
      intro f a b
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      rw [map_mul, map_prod]
      calc (∏ x : n, starRingEnd ℂ (V (f x) (g.1 x))) * starRingEnd ℂ ((σ g) a b) *
            ((∏ i : n, V (f i) (h.1 i)) * (σ h) a b)
          = ((∏ i : n, starRingEnd ℂ (V (f i) (g.1 i))) * (∏ i : n, V (f i) (h.1 i))) *
            (starRingEnd ℂ ((σ g) a b) * (σ h) a b) := by ring
        _ = (∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
            (starRingEnd ℂ ((σ g) a b) * (σ h) a b) := by rw [← Finset.prod_mul_distrib]
    simp_rw [h2]
    -- Swap sums so `∑ g, ∑ h` are outermost and `∑ f`, `∑ a, ∑ b` factor!
    have hswap1 :
        ∑ f : n → n, ∑ a : Fin d, ∑ b : Fin d, ∑ g : H, ∑ h : H,
          (∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
          (starRingEnd ℂ ((σ g) a b) * (σ h) a b) =
        ∑ g : H, ∑ h : H,
          (∑ f : n → n, ∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
          (∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ ((σ g) a b) * (σ h) a b) := by
      -- Move `∑ g, ∑ h` past `∑ b`, `∑ a`, `∑ f`
      have inner : ∀ (f : n → n),
          ∑ a : Fin d, ∑ b : Fin d, ∑ g : H, ∑ h : H,
            (∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
            (starRingEnd ℂ ((σ g) a b) * (σ h) a b) =
          ∑ g : H, ∑ h : H,
            (∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
            (∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ ((σ g) a b) * (σ h) a b) := by
        intro f
        trans ∑ a : Fin d, ∑ g : H, ∑ h : H, ∑ b : Fin d,
            (∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) *
            (starRingEnd ℂ ((σ g) a b) * (σ h) a b)
        · apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro g _
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro g _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
      simp_rw [inner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _
      rw [Finset.sum_mul]
    rw [hswap1]
    -- Evaluate `∑ f` = `∏ i, A (g i) (h i)` via `Fintype.prod_sum`
    have h_fsum : ∀ g h : H,
        (∑ f : n → n, ∏ i : n, starRingEnd ℂ (V (f i) (g.1 i)) * V (f i) (h.1 i)) =
          ∏ i : n, A (g.1 i) (h.1 i) := by
      intro g h
      rw [← Fintype.prod_sum (fun i r => starRingEnd ℂ (V r (g.1 i)) * V r (h.1 i))]
      apply Finset.prod_congr rfl; intro i _
      rw [hV, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro r _
      simp [Matrix.conjTranspose_apply]
    -- Evaluate `∑ a, ∑ b` = `repChar σ (h * g⁻¹)` using unitarity of `σ`!
    have h_absum : ∀ g h : H,
        (∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ ((σ g) a b) * (σ h) a b) =
          repChar σ (h * g⁻¹) := by
      intro g h
      have hinv : (σ g)ᴴ = σ g⁻¹ := by
        have h1 : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        calc (σ g)ᴴ = (σ g)ᴴ * (σ g * σ g⁻¹) := by rw [h1, Matrix.mul_one]
        _ = ((σ g)ᴴ * σ g) * σ g⁻¹ := by rw [Matrix.mul_assoc]
        _ = σ g⁻¹ := by rw [hU g, Matrix.one_mul]
      have htr : ((σ g)ᴴ * (σ h)).trace = repChar σ (h * g⁻¹) := by
        rw [hinv, ← map_mul]
        have := repChar_conj σ h (g⁻¹ * h)
        have hconj : h * (g⁻¹ * h) * h⁻¹ = h * g⁻¹ := by group
        rw [hconj] at this
        exact this.symm
      rw [← htr, Matrix.trace, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [h_fsum, h_absum]
    -- Reindex `(g, h) ↦ (g, τ = h * g⁻¹)`!
    have h_reindex : ∀ g : H,
        ∑ h : H, (∏ i : n, A (g.1 i) (h.1 i)) * repChar σ (h * g⁻¹) =
          immanant H (repChar σ) A := by
      intro g
      unfold immanant
      refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ (fun h => ?_)
      change (∏ i : n, A (g.1 i) (h.1 i)) * repChar σ (h * g⁻¹) =
        repChar σ (h * g⁻¹) * ∏ i : n, A i ((h * g⁻¹).1 i)
      rw [mul_comm (repChar σ (h * g⁻¹))]
      congr 1
      refine Fintype.prod_equiv g.1 (fun i => A (g.1 i) (h.1 i))
        (fun j => A j ((h * g⁻¹).1 j)) (fun i => ?_)
      change A (g.1 i) (h.1 i) = A (g.1 i) (h.1 (g.1⁻¹ (g.1 i)))
      simp
    simp_rw [h_reindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := H)
  have h_im := congrArg Complex.im h_ident
  have h_re := congrArg Complex.re h_ident
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, sub_zero] at h_im h_re
  constructor
  · have := mul_eq_zero.mp h_im.symm
    exact this.resolve_left hcard_pos.ne'
  · nlinarith

/-- The permanent of a PSD matrix is real and nonnegative. -/
theorem permanent_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (permanent A).im = 0 ∧ 0 ≤ (permanent A).re := by
  let triv : (⊤ : Subgroup (Equiv.Perm n)) →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (Matrix.one_mul 1).symm }
  have hEq : immanant (⊤ : Subgroup (Equiv.Perm n)) (repChar triv) A = permanent A := by
    classical
    unfold immanant permanent
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _) _ _ (fun σ => ?_)
    simp [triv, repChar, Matrix.trace_one]
  rw [← hEq]
  exact immanant_nonneg_of_rep ⊤ triv hA

/-- For a PSD matrix `A`, `|A i j|² ≤ (A i i).re * (A j j).re`. -/
lemma posSemidef_normSq_le_mul_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (i j : n) :
    Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
  let e : Fin 2 → n := ![i, j]
  have h2 : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hdet := h2.det_nonneg
  rw [Complex.le_def, Matrix.det_fin_two] at hdet
  have hre := hdet.1
  have hHerm : A j i = starRingEnd ℂ (A i j) := by
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hii_im : (A i i).im = 0 := (Complex.le_def.mp (hA.diag_nonneg (i := i))).2.symm
  have hjj_im : (A j j).im = 0 := (Complex.le_def.mp (hA.diag_nonneg (i := j))).2.symm
  simp only [Matrix.submatrix_apply, e, Matrix.cons_val_zero, Matrix.cons_val_one,
    hHerm, Complex.sub_re, Complex.mul_re, Complex.mul_conj, Complex.ofReal_re,
    hii_im, hjj_im, mul_zero, sub_zero, Complex.zero_re] at hre
  linarith

/-- For a correlation matrix (`A.PosSemidef` and `∀ i, A i i = 1`), `0 ≤ normSq (A i j) ≤ 1`. -/
lemma corr_normSq_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) (i j : n) :
    Complex.normSq (A i j) ≤ 1 := by
  have h := posSemidef_normSq_le_mul_diag hA i j
  simp [hdiag] at h
  exact h

/-! ### 2. Hadamard's Inequality (`det A ≤ 1` for correlation matrices) -/

/-- Hadamard's inequality for correlation matrices of any order `m ≥ 1`:
if `A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ` is PSD with `∀ i, A i i = 1`, then `(A.det).re ≤ 1`. -/
theorem hadamard_corr {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1) :
    (A.det).re ≤ 1 := by
  let lam : Fin (m + 1) → ℝ := hA.isHermitian.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hA.eigenvalues_nonneg i
  have hdet_eq : A.det = ((∏ i : Fin (m + 1), lam i : ℝ) : ℂ) := by
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := hA.isHermitian.eigenvectorUnitary
    have hsp : A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := hA.isHermitian.spectral_theorem
    have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
    have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
    calc A.det = (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ).det := by rw [← hsp]
    _ = U.det * (Matrix.diagonal (RCLike.ofReal ∘ lam)).det * Uᴴ.det := by
          simp [Matrix.det_mul]
    _ = (U.det * Uᴴ.det) * (Matrix.diagonal (RCLike.ofReal ∘ lam)).det := by ring
    _ = (Matrix.diagonal (RCLike.ofReal ∘ lam)).det := by rw [hUdet, one_mul]
    _ = ∏ i : Fin (m + 1), (lam i : ℂ) := by
          rw [Matrix.det_diagonal]; rfl
    _ = ((∏ i : Fin (m + 1), lam i : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm
  have htr_eq : ∑ i : Fin (m + 1), lam i = (m + 1 : ℝ) := by
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := hA.isHermitian.eigenvectorUnitary
    have hsp : A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := hA.isHermitian.spectral_theorem
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    have htrC : A.trace = ((∑ i : Fin (m + 1), lam i : ℝ) : ℂ) := by
      calc A.trace = (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ).trace := by rw [← hsp]
      _ = (Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ lam))).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (RCLike.ofReal ∘ lam)).trace := by
            rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = ∑ i : Fin (m + 1), (lam i : ℂ) := by
            simp [Matrix.trace]
      _ = ((∑ i : Fin (m + 1), lam i : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
    have htr1 : A.trace = ((m + 1 : ℝ) : ℂ) := by
      simp [Matrix.trace, hdiag]
    have hre := congrArg Complex.re (htrC.symm.trans htr1)
    simpa using hre
  rw [hdet_eq, Complex.ofReal_re]
  let w : Fin (m + 1) → ℝ := fun _ => ((m + 1 : ℝ))⁻¹
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ w i := fun _ _ => by
    simp only [w]; positivity
  have hw_sum : ∑ i : Fin (m + 1), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hm_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w lam hw_nn hw_sum
    (fun i _ => hlam_nn i)
  have hrhs : ∑ i : Fin (m + 1), w i * lam i = 1 := by
    rw [← Finset.mul_sum, htr_eq]
    exact inv_mul_cancel₀ hm_pos.ne'
  rw [hrhs] at hamgm
  have hlhs_nn : 0 ≤ ∏ i : Fin (m + 1), lam i ^ w i :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hlam_nn i) _
  have hpow : (∏ i : Fin (m + 1), lam i ^ w i) ^ (m + 1) ≤ 1 ^ (m + 1) :=
    pow_le_pow_left₀ hlhs_nn hamgm (m + 1)
  rw [one_pow, ← Finset.prod_pow] at hpow
  have hsimp : ∀ i : Fin (m + 1), (lam i ^ w i) ^ (m + 1) = lam i := by
    intro i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_nn i)]
    have h1 : w i * ((m + 1 : ℕ) : ℝ) = 1 := by
      simp only [w, Nat.cast_add, Nat.cast_one]
      exact inv_mul_cancel₀ hm_pos.ne'
    rw [h1, Real.rpow_one]
  simpa only [hsimp] using hpow

/-! ### 3. General `(1, n-1)` Lieb Block Inequality (All `n ≥ 2` at once!) -/

/-- General `(1, n+1)` Lieb block inequality via an exact single-tensor-norm identity:
for any `A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ` with `A.PosSemidef`,
`per(A) ≥ A 0 0 * per(A.submatrix Fin.succ Fin.succ)`. -/
theorem lieb_split_one_zero {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hA : A.PosSemidef) :
    ((A 0 0 * permanent (A.submatrix Fin.succ Fin.succ)).re) ≤ (permanent A).re := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hA
  have hHerm : ∀ i j, starRingEnd ℂ (A i j) = A j i := by
    intro i j
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using this
  -- Define `w (r : Fin n → Fin (n + 2)) := ∑ k : Fin (n+1), A 0 k.succ * ∑ π : Perm (Fin n), ∏ j, V (r j) (k.succAbove (π j)).succ`
  let w : (Fin n → Fin (n + 2)) → ℂ := fun r =>
    ∑ k : Fin (n + 1), A 0 k.succ *
      ∑ π : Equiv.Perm (Fin n), ∏ j : Fin n, V (r j) (k.succAbove (π j)).succ
  let S_real : ℝ := ∑ r : Fin n → Fin (n + 2), Complex.normSq (w r)
  have hS_nn : 0 ≤ S_real := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  -- Expand `((S_real : ℝ) : ℂ)` = `n! * (permanent A - A 0 0 * permanent (A.submatrix Fin.succ Fin.succ))`!
  have h_diff : ((S_real : ℝ) : ℂ) =
      ((Nat.factorial n : ℝ) : ℂ) *
        (permanent A - A 0 0 * permanent (A.submatrix Fin.succ Fin.succ)) := by
    -- Step 1: Expand `normSq (w r) = conj(w r) * w r` and push `∑ r` inside
    have hstep1 : ((S_real : ℝ) : ℂ) =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          A k.succ 0 * A 0 l.succ *
            ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n),
              ∏ j : Fin n, A (k.succAbove (π₁ j)).succ (l.succAbove (π₂ j)).succ := by
      have h0 : ((S_real : ℝ) : ℂ) = ∑ r : Fin n → Fin (n + 2), starRingEnd ℂ (w r) * w r := by
        simp only [S_real, Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [mul_comm, Complex.mul_conj]
      rw [h0]
      have hterm : ∀ r : Fin n → Fin (n + 2),
          starRingEnd ℂ (w r) * w r =
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              A k.succ 0 * A 0 l.succ *
                ∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n),
                  ∏ j : Fin n,
                    starRingEnd ℂ (V (r j) (k.succAbove (π₁ j)).succ) *
                      V (r j) (l.succAbove (π₂ j)).succ := by
        intro r
        simp only [w, map_sum, map_mul, map_prod, hHerm]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        have hmul : (A k.succ 0 * ∑ π₁ : Equiv.Perm (Fin n),
              ∏ j : Fin n, starRingEnd ℂ (V (r j) (k.succAbove (π₁ j)).succ)) *
            (A 0 l.succ * ∑ π₂ : Equiv.Perm (Fin n),
              ∏ j : Fin n, V (r j) (l.succAbove (π₂ j)).succ) =
            A k.succ 0 * A 0 l.succ *
              ((∑ π₁ : Equiv.Perm (Fin n),
                  ∏ j : Fin n, starRingEnd ℂ (V (r j) (k.succAbove (π₁ j)).succ)) *
               (∑ π₂ : Equiv.Perm (Fin n),
                  ∏ j : Fin n, V (r j) (l.succAbove (π₂ j)).succ)) := by ring
        rw [hmul]
        congr 1
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro π₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro π₂ _
        rw [← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π₂ _
      rw [← Fintype.prod_sum (fun j a =>
        starRingEnd ℂ (V a (k.succAbove (π₁ j)).succ) * V a (l.succAbove (π₂ j)).succ)]
      apply Finset.prod_congr rfl; intro j _
      rw [hV, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _
      simp [Matrix.conjTranspose_apply]
    -- Step 2: Collapse `∑ π₁, ∑ π₂` to `n! * ∑ τ`
    have hstep2 : ∀ k l : Fin (n + 1),
        (∑ π₁ : Equiv.Perm (Fin n), ∑ π₂ : Equiv.Perm (Fin n),
          ∏ j : Fin n, A (k.succAbove (π₁ j)).succ (l.succAbove (π₂ j)).succ) =
        ((Nat.factorial n : ℝ) : ℂ) *
          ∑ τ : Equiv.Perm (Fin n),
            ∏ j : Fin n, A (k.succAbove j).succ (l.succAbove (τ j)).succ := by
      intro k l
      have hinner : ∀ π₁ : Equiv.Perm (Fin n),
          (∑ π₂ : Equiv.Perm (Fin n),
            ∏ j : Fin n, A (k.succAbove (π₁ j)).succ (l.succAbove (π₂ j)).succ) =
          ∑ τ : Equiv.Perm (Fin n),
            ∏ j : Fin n, A (k.succAbove j).succ (l.succAbove (τ j)).succ := by
        intro π₁
        refine Fintype.sum_equiv (Equiv.mulRight π₁⁻¹) _ _ (fun π₂ => ?_)
        refine Fintype.prod_equiv π₁ _ _ (fun j => ?_)
        simp [Equiv.Perm.mul_apply]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, Complex.ofReal_natCast]
    rw [hstep1]
    simp_rw [hstep2]
    have hpull :
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          A k.succ 0 * A 0 l.succ *
            (((Nat.factorial n : ℝ) : ℂ) *
              ∑ τ : Equiv.Perm (Fin n),
                ∏ j : Fin n, A (k.succAbove j).succ (l.succAbove (τ j)).succ) =
        ((Nat.factorial n : ℝ) : ℂ) *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
            A k.succ 0 * A 0 l.succ *
              ∏ j : Fin n, A (k.succAbove j).succ (l.succAbove (τ j)).succ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro τ _; ring
    rw [hpull]
    congr 1
    -- Step 3: Bijection between `Fin (n+1) × Fin (n+1) × Perm (Fin n)` and `{σ : Perm (Fin (n+2)) | σ 0 ≠ 0}`!
    classical
    let S_fix : Finset (Equiv.Perm (Fin (n + 2))) := Finset.univ.filter (fun σ => σ 0 = 0)
    let S_mov : Finset (Equiv.Perm (Fin (n + 2))) := Finset.univ.filter (fun σ => σ 0 ≠ 0)
    have hper_split : permanent A =
        (∑ σ ∈ S_fix, ∏ i, A i (σ i)) + (∑ σ ∈ S_mov, ∏ i, A i (σ i)) := by
      unfold permanent
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin (n + 2)) => σ 0 = 0) _).symm
    have hfix_eq : ∑ σ ∈ S_fix, ∏ i, A i (σ i) = A 0 0 * permanent (A.submatrix Fin.succ Fin.succ) := by
      unfold permanent
      rw [Finset.mul_sum]
      -- Bijection `Perm (Fin (n+1)) ≃ S_fix` sending `τ` to `0 ↦ 0, i.succ ↦ (τ i).succ`
      let lift : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin (n + 2)) := fun τ =>
        { toFun := Fin.cases 0 (fun i => (τ i).succ)
          invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
          left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
          right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
      symm
      refine Finset.sum_nbij' lift
        (fun σ =>
          if h0 : σ 0 = 0 then
            { toFun := fun i => (σ i.succ).pred (by
                intro h
                have := σ.injective (h.trans h0.symm)
                exact Fin.succ_ne_zero i this)
              invFun := fun i => (σ.symm i.succ).pred (by
                intro h
                have : σ 0 = i.succ := by rw [← h, Equiv.apply_symm_apply]
                exact Fin.succ_ne_zero i (this.symm.trans h0))
              left_inv := fun i => by
                apply Fin.succ_injective
                simp [Fin.succ_pred]
              right_inv := fun i => by
                apply Fin.succ_injective
                simp [Fin.succ_pred] }
          else 1)
        (fun τ _ => by simp [S_fix, lift])
        (fun σ _ => Finset.mem_univ _)
        (fun τ _ => by
          ext i
          simp [lift])
        (fun σ hσ => by
          have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [lift, h0]
          · intro j; simp [lift, h0])
        (fun τ _ => by
          symm
          rw [Fin.prod_univ_succ]
          simp [lift, Matrix.submatrix_apply])
    rw [hper_split, hfix_eq, add_sub_cancel_left]
    -- Bijection `(k, l, τ) ↦ σ ∈ S_mov` with `σ 0 = l.succ`, `σ k.succ = 0`,
    -- `σ (k.succAbove j).succ = (l.succAbove (τ j)).succ`!
    -- Rewrite the triple sum over `Fin (n+1) × Fin (n+1) × Perm (Fin n)`
    have htriple :
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
          A k.succ 0 * A 0 l.succ *
            ∏ j : Fin n, A (k.succAbove j).succ (l.succAbove (τ j)).succ =
        ∑ p : Fin (n + 1) × Fin (n + 1) × Equiv.Perm (Fin n),
          A p.1.succ 0 * A 0 p.2.1.succ *
            ∏ j : Fin n, A (p.1.succAbove j).succ (p.2.1.succAbove (p.2.2 j)).succ := by
      simp only [Fintype.sum_prod_type]
    rw [htriple]
    -- Build `gapEquiv k : Option (Fin n) ≃ Fin (n + 1)` cleanly via `Equiv.ofBijective`!
    let gapFun (k : Fin (n + 1)) : Option (Fin n) → Fin (n + 1)
      | none => k
      | some j => k.succAbove j
    have hgap_bij : ∀ k : Fin (n + 1), Function.Bijective (gapFun k) := by
      intro k
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact absurd hab.symm (Fin.succAbove_ne k j)
      | some i =>
        cases b with
        | none => exact absurd hab (Fin.succAbove_ne k i)
        | some j => exact congrArg some (Fin.succAbove_right_injective hab)
    let gapEquiv (k : Fin (n + 1)) : Option (Fin n) ≃ Fin (n + 1) :=
      Equiv.ofBijective (gapFun k) (hgap_bij k)
    let swapNone : Option (Option (Fin n)) ≃ Option (Option (Fin n)) :=
      { toFun := fun x => match x with
          | none => some none
          | some none => none
          | some (some j) => some (some j)
        invFun := fun x => match x with
          | none => some none
          | some none => none
          | some (some j) => some (some j)
        left_inv := fun x => by rcases x with _ | (_ | _) <;> rfl
        right_inv := fun x => by rcases x with _ | (_ | _) <;> rfl }
    let optFin (m : ℕ) : Fin (m + 1) ≃ Option (Fin m) :=
      { toFun := Fin.cases none some
        invFun := fun o => match o with | none => 0 | some i => i.succ
        left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun o => by rcases o with _ | _ <;> rfl }
    let mkPerm (p : Fin (n + 1) × Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
      let k := p.1
      let l := p.2.1
      let τ := p.2.2
      (((optFin (n + 1)).trans (Equiv.optionCongr (gapEquiv k).symm)).trans
        (swapNone.trans (Equiv.optionCongr (Equiv.optionCongr τ)))).trans
        ((Equiv.optionCongr (gapEquiv l)).trans (optFin (n + 1)).symm)
    have hmk_zero : ∀ p, mkPerm p 0 = p.2.1.succ := by
      intro ⟨k, l, τ⟩
      simp only [mkPerm, Equiv.trans_apply, optFin, Equiv.coe_fn_mk, Fin.cases_zero,
        Equiv.optionCongr_apply, Option.map_none, swapNone, Option.map_some,
        gapEquiv, Equiv.ofBijective_apply, gapFun, Equiv.coe_fn_symm_mk]
    have hmk_k : ∀ p, mkPerm p p.1.succ = 0 := by
      intro ⟨k, l, τ⟩
      have hgk : (gapEquiv k).symm k = none := (gapEquiv k).symm_apply_eq.mpr rfl
      simp only [mkPerm, Equiv.trans_apply, optFin, Equiv.coe_fn_mk, Fin.cases_succ,
        Equiv.optionCongr_apply, Option.map_some, hgk, swapNone, Option.map_none,
        Equiv.coe_fn_symm_mk]
    have hmk_above : ∀ p (j : Fin n),
        mkPerm p (p.1.succAbove j).succ = (p.2.1.succAbove (p.2.2 j)).succ := by
      intro ⟨k, l, τ⟩ j
      have hgk : (gapEquiv k).symm (k.succAbove j) = some j :=
        (gapEquiv k).symm_apply_eq.mpr rfl
      simp only [mkPerm, Equiv.trans_apply, optFin, Equiv.coe_fn_mk, Fin.cases_succ,
        Equiv.optionCongr_apply, Option.map_some, hgk, swapNone,
        gapEquiv, Equiv.ofBijective_apply, gapFun, Equiv.coe_fn_symm_mk]
    have hmk_inj : Function.Injective mkPerm := by
      rintro ⟨k₁, l₁, τ₁⟩ ⟨k₂, l₂, τ₂⟩ h
      have hl : l₁ = l₂ := Fin.succ_injective _ (by
        have := Equiv.congr_fun h 0
        rwa [hmk_zero, hmk_zero] at this)
      have hk : k₁ = k₂ := by
        have h1 : mkPerm (k₁, l₁, τ₁) k₁.succ = mkPerm (k₂, l₂, τ₂) k₂.succ := by
          rw [hmk_k, hmk_k]
        rw [h] at h1
        exact Fin.succ_injective _ ((mkPerm (k₂, l₂, τ₂)).injective h1)
      subst hk; subst hl
      have hτ : τ₁ = τ₂ := by
        ext j
        have := Equiv.congr_fun h (k₁.succAbove j).succ
        rw [hmk_above, hmk_above] at this
        exact congrArg Fin.val (Fin.succAbove_right_injective (Fin.succ_injective _ this))
      subst hτ; rfl
    have hcard_fix : S_fix.card = Nat.factorial (n + 1) := by
      let lift : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin (n + 2)) := fun τ =>
        { toFun := Fin.cases 0 (fun i => (τ i).succ)
          invFun := Fin.cases 0 (fun i => (τ.symm i).succ)
          left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
          right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
      have hcard_eq : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card = S_fix.card := by
        refine Finset.card_nbij' lift
          (fun σ =>
            if h0 : σ 0 = 0 then
              { toFun := fun i => (σ i.succ).pred (fun h => Fin.succ_ne_zero i (σ.injective (h.trans h0.symm)))
                invFun := fun i => (σ.symm i.succ).pred (fun h => by
                  have : σ 0 = i.succ := by rw [← h, Equiv.apply_symm_apply]
                  exact Fin.succ_ne_zero i (this.symm.trans h0))
                left_inv := fun i => by apply Fin.succ_injective; simp [Fin.succ_pred]
                right_inv := fun i => by apply Fin.succ_injective; simp [Fin.succ_pred] }
            else 1)
          (fun τ _ => by simp [S_fix, lift])
          (fun _ _ => Finset.mem_univ _)
          (fun τ _ => by ext i; simp [lift])
          (fun σ hσ => by
            have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
            ext i; refine Fin.cases ?_ ?_ i <;> simp [lift, h0])
      rw [← hcard_eq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcard_mov : S_mov.card = (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Equiv.Perm (Fin n))).card := by
      have hsum_card : S_fix.card + S_mov.card = Nat.factorial (n + 2) := by
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 2))))) (p := fun σ => σ 0 = 0)
        simpa [S_fix, S_mov, Fintype.card_perm, Fintype.card_fin] using this
      have hfac : Nat.factorial (n + 2) = (n + 2) * Nat.factorial (n + 1) := Nat.factorial_succ (n + 1)
      have hfac1 : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]
      nlinarith
    have hmk_maps : Set.MapsTo mkPerm (↑(Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Equiv.Perm (Fin n)))) (↑S_mov) := by
      intro p _
      simp [S_mov, hmk_zero]
    have hmk_surj : Set.SurjOn mkPerm (↑(Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Equiv.Perm (Fin n)))) (↑S_mov) :=
      Finset.surjOn_of_injOn_of_card_le mkPerm hmk_maps
        (fun a _ b _ h => hmk_inj h) (le_of_eq hcard_mov)
    refine Finset.sum_nbij mkPerm (fun p _ => hmk_maps (Finset.mem_univ p))
      (fun a _ b _ h => hmk_inj h) hmk_surj (fun p _ => ?_)
    -- Show `∏ i : Fin (n+2), A i (mkPerm p i) = A p.1.succ 0 * A 0 p.2.1.succ * ∏ j, A (p.1.succAbove j).succ (p.2.1.succAbove (p.2.2 j)).succ`
    rw [Fin.prod_univ_succ, hmk_zero]
    have hprod_gap : ∏ i : Fin (n + 1), A i.succ (mkPerm p i.succ) =
        A p.1.succ 0 * ∏ j : Fin n, A (p.1.succAbove j).succ (p.2.1.succAbove (p.2.2 j)).succ := by
      rw [← Fintype.prod_equiv (gapEquiv p.1)
        (fun o => A (gapEquiv p.1 o).succ (mkPerm p (gapEquiv p.1 o).succ))
        (fun i => A i.succ (mkPerm p i.succ)) (fun _ => rfl)]
      rw [Fintype.prod_option]
      simp only [gapEquiv, Equiv.ofBijective_apply, gapFun, hmk_k, hmk_above]
    rw [hprod_gap]
    ring
  have hre := congrArg Complex.re h_diff
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re] at hre
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  nlinarith

end LiebSubgroup
