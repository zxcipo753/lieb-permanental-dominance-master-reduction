module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb
public import LiebMasterReductionLean.FiveCaseBlockBounds

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

attribute [local instance] Classical.propDecidable

/-! ### Complete Proof of Lieb's General Subgroup Conjecture for Orders `n = 2` and `n = 3`

Covers ALL subgroups of `S_2` (2 classes, 3 irreps) and ALL subgroups of `S_3` (4 classes, 10 irreps),
including the crucial non-real character `(C_3, ω_3)` via a self-contained 5-line Schur-complement SOS!
-/

/-! #### 1. Order `n = 2` -/

theorem lieb_general_subgroup_order_two
    (H : Subgroup (Equiv.Perm (Fin 2)))
    {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    (immanant H (repChar ρ) A).re ≤ (d : ℝ) * (permanent A).re := by
  classical
  have hd_pos : 0 < d := hρ.pos_deg
  -- Scale by `1 / d` and reduce to correlation matrices!
  suffices hcorr : ∀ B : Matrix (Fin 2) (Fin 2) ℂ, B.PosSemidef → (∀ i, B i i = 1) →
      (immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) B).re ≤ (permanent B).re by
    have hmain := reduce_to_correlation H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) hA hcorr
    have himm : immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) A =
        ((d : ℂ)⁻¹) * immanant H (repChar ρ) A := by
      unfold immanant; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
    rw [himm] at hmain
    have hre : (((d : ℂ)⁻¹) * immanant H (repChar ρ) A).re = (d : ℝ)⁻¹ * (immanant H (repChar ρ) A).re := by
      rw [show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      simp [Complex.mul_re]
    rw [hre] at hmain
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have := mul_le_mul_of_nonneg_left hmain (le_of_lt hd_r)
    rwa [← mul_assoc, mul_inv_cancel₀ hd_r.ne', one_mul] at this
  intro B hB hdiag
  -- For ANY `H ≤ S_2` and ANY `ρ` with `|χ_ρ(σ)| ≤ d`, even triangle inequality works for `S_2`!
  -- Because `|B 0 1 * B 1 0| = yEntry B 0 1 ≥ 0` and `permanent B = 1 + yEntry B 0 1`!
  have hbound : ∀ σ : H, Complex.normSq (repChar ρ σ) ≤ (d : ℝ) ^ 2 := by
    intro σ
    obtain ⟨σU, hU, hχ⟩ := weyl_unitarian_trick ρ
    rw [← hχ σ, repChar, Matrix.trace]
    simp only [Matrix.diag_apply]
    -- Every entry of a unitary matrix has `|U i i| ≤ 1`, so `|Tr(U)| ≤ d`!
    have hent : ∀ i : Fin d, ‖(σU σ) i i‖ ≤ 1 := by
      intro i
      have hcol : ∑ k : Fin d, Complex.normSq ((σU σ) k i) = 1 := by
        have h1 := congrFun (congrFun (hU σ) i) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          RCLike.star_def] at h1
        have hre := congrArg Complex.re h1
        simp only [Complex.re_sum, Complex.one_re] at hre
        have hterm : ∀ k : Fin d, (starRingEnd ℂ ((σU σ) k i) * (σU σ) k i).re =
            Complex.normSq ((σU σ) k i) := fun k => by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simp_rw [hterm] at hre
        exact hre
      have hle : Complex.normSq ((σU σ) i i) ≤ 1 := by
        have := Finset.single_le_sum (f := fun k => Complex.normSq ((σU σ) k i))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        linarith
      rw [Complex.normSq_eq_norm_sq] at hle
      nlinarith [norm_nonneg ((σU σ) i i)]
    have htr : ‖∑ i : Fin d, (σU σ) i i‖ ≤ (d : ℝ) := by
      calc ‖∑ i : Fin d, (σU σ) i i‖ ≤ ∑ i : Fin d, ‖(σU σ) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hent i
      _ = (d : ℝ) := by simp
    rw [Complex.normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (∑ i : Fin d, (σU σ) i i)]) htr
  -- Every element of `H ≤ S_2` is either `1` or `swap 0 1`, and for both `∏ i, B i (σ i)` is real ≥ 0!
  have hprod_nn : ∀ σ : Equiv.Perm (Fin 2),
      (∏ i : Fin 2, B i (σ i)).im = 0 ∧ 0 ≤ (∏ i : Fin 2, B i (σ i)).re := by
    intro σ
    have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      have : σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by revert σ; decide
      simpa using this
    rcases hcases with rfl | rfl
    · simp [hdiag]
    · have h10 : B 1 0 = starRingEnd ℂ (B 0 1) := by
        have := congrFun (congrFun hB.isHermitian.eq 1) 0
        simpa [Matrix.conjTranspose_apply] using this.symm
      simp only [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, h10,
        Complex.mul_conj]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  have hterm_le : ∀ σ : H,
      (((d : ℂ)⁻¹) * repChar ρ σ * ∏ i : Fin 2, B i (σ.1 i)).re ≤ (∏ i : Fin 2, B i (σ.1 i)).re := by
    intro σ
    have hp := hprod_nn σ.1
    have hre1 : (((d : ℂ)⁻¹) * repChar ρ σ * ∏ i : Fin 2, B i (σ.1 i)).re =
        ((d : ℝ)⁻¹ * (repChar ρ σ).re) * (∏ i : Fin 2, B i (σ.1 i)).re := by
      rw [Complex.mul_re, hp.1, mul_zero, sub_zero]
      rw [show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre1]
    have hre_le : (repChar ρ σ).re ≤ (d : ℝ) := by
      have hb := hbound σ
      rw [Complex.normSq_apply] at hb
      nlinarith [sq_nonneg (repChar ρ σ).im]
    have hdiv_le : (d : ℝ)⁻¹ * (repChar ρ σ).re ≤ 1 := by
      have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have := mul_le_mul_of_nonneg_left hre_le (inv_nonneg.mpr (le_of_lt hd_r))
      rwa [inv_mul_cancel₀ hd_r.ne'] at this
    nlinarith [hp.2]
  unfold immanant permanent
  rw [Complex.re_sum, Complex.re_sum]
  calc ∑ σ : H, (((d : ℂ)⁻¹) * repChar ρ σ * ∏ i : Fin 2, B i (σ.1 i)).re
      ≤ ∑ σ : H, (∏ i : Fin 2, B i (σ.1 i)).re := Finset.sum_le_sum fun σ _ => hterm_le σ
    _ = ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 2) => τ ∈ H),
          (∏ i : Fin 2, B i (σ i)).re := by
        refine Finset.sum_nbij Subtype.val
          (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun τ hτ => ⟨⟨τ, (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    _ ≤ ∑ τ : Equiv.Perm (Fin 2), (∏ i : Fin 2, B i (τ i)).re :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun τ _ _ => (hprod_nn τ).2)

/-! #### 2. The Non-Real Character `(C_3, ω_3)` via Schur-Complement SOS -/

/-- The canonical 3-cycle `(0 1 2)` in `S_3`. -/
def c3Gen : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The alternating subgroup `C_3 = A_3 ≤ S_3`. -/
def C3Subgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c3Gen

/-- Primitive cube root of unity `ω_3 = -1/2 + i √3 / 2`. -/
noncomputable def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, omega3, Complex.mul_re, Complex.mul_im, Complex.one_re]
    ring_nf; simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  · simp only [pow_succ, pow_zero, one_mul, omega3, Complex.mul_re, Complex.mul_im, Complex.one_im]
    ring_nf
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, Real.sq_sqrt (by norm_num)]
    ring

lemma omega3_sq_eq_conj : omega3 ^ 2 = starRingEnd ℂ omega3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, omega3, Complex.mul_re, Complex.conj_re]
    nlinarith [h3]
  · simp only [sq, omega3, Complex.mul_im, Complex.conj_im]
    ring

/-- Core `(C_3, ω_3)` inequality for correlation matrices `B ∈ H_3^+`:
`(per_3 B).re - (d_{ω_3}^{C_3} B).re = S3 B + (3/2) T3 B + (√3 / 2) * 2 Im(B 0 1 * B 1 2 * B 2 0) ≥ 0`!
Proved via the 5-line exact Schur-complement SOS identity! -/
theorem order3_c3_omega_core {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    0 ≤ S3 B + (3 / 2 : ℝ) * T3 B + sgn * (Real.sqrt 3) * (B 0 1 * B 1 2 * B 2 0).im := by
  -- Step 1: Diagonal unitary phase gauge so `B 0 1 = r₁ ≥ 0` and `B 0 2 = r₂ ≥ 0`!
  -- Actually we don't even need to construct a diagonal unitary matrix!
  -- Write `B 0 1 * B 1 2 * B 2 0 = (B 0 1 * B 2 0) * B 1 2`!
  -- Wait: if `B 0 1 = 0` or `B 0 2 = 0`, then `B 0 1 * B 1 2 * B 2 0 = 0`, so LHS = `S3 B ≥ 0`!
  by_cases h01 : B 0 1 = 0
  · have : B 0 1 * B 1 2 * B 2 0 = 0 := by simp [h01]
    simp only [T3, this, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
    dsimp [S3]; linarith [yEntry_nonneg B 0 1, yEntry_nonneg B 1 2, yEntry_nonneg B 0 2]
  by_cases h02 : B 0 2 = 0
  · have h20 : B 2 0 = 0 := by
      have := congrFun (congrFun hB.isHermitian.eq 2) 0
      simpa [Matrix.conjTranspose_apply, h02] using this.symm
    have : B 0 1 * B 1 2 * B 2 0 = 0 := by simp [h20]
    simp only [T3, this, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
    dsimp [S3]; linarith [yEntry_nonneg B 0 1, yEntry_nonneg B 1 2, yEntry_nonneg B 0 2]
  -- Both `r₁ = ‖B 0 1‖ > 0` and `r₂ = ‖B 0 2‖ > 0`!
  let r1 : ℝ := ‖B 0 1‖
  let r2 : ℝ := ‖B 0 2‖
  have hr1_pos : 0 < r1 := norm_pos_iff.mpr h01
  have hr2_pos : 0 < r2 := norm_pos_iff.mpr h02
  let x : ℝ := r1 ^ 2
  let y : ℝ := r2 ^ 2
  have hx_eq : x = yEntry B 0 1 := by simp [x, r1, yEntry, Complex.normSq_eq_norm_sq]
  have hy_eq : y = yEntry B 0 2 := by simp [y, r2, yEntry, Complex.normSq_eq_norm_sq]
  have hx0 : 0 ≤ x := sq_nonneg r1
  have hy0 : 0 ≤ y := sq_nonneg r2
  have hx1 : x ≤ 1 := by rw [hx_eq]; exact yEntry_le_one hB hdiag 0 1
  have hy1 : y ≤ 1 := by rw [hy_eq]; exact yEntry_le_one hB hdiag 0 2
  -- Define unit phases `u1 = B 0 1 / r1`, `u2 = B 0 2 / r2` and rotated entry `z = conj(u1) * B 1 2 * u2`!
  -- Then `B 0 1 * B 1 2 * B 2 0 = r1 * r2 * z` (Wait: `B 2 0 = conj(B 0 2) = r2 * conj(u2)`,
  -- so `B 0 1 * B 1 2 * B 2 0 = r1 * r2 * (u1 * B 1 2 * conj(u2))`!)
  let u1 : ℂ := B 0 1 / (r1 : ℂ)
  let u2 : ℂ := B 0 2 / (r2 : ℂ)
  have hu1_norm : Complex.normSq u1 = 1 := by
    simp only [u1, map_div₀, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr1_pos, r1]
    field_simp [hr1_pos.ne']
  have hu2_norm : Complex.normSq u2 = 1 := by
    simp only [u2, map_div₀, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr2_pos, r2]
    field_simp [hr2_pos.ne']
  let z : ℂ := u1 * B 1 2 * starRingEnd ℂ u2
  have h20 : B 2 0 = starRingEnd ℂ (B 0 2) := by
    have := congrFun (congrFun hB.isHermitian.eq 2) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hprod_z : B 0 1 * B 1 2 * B 2 0 = ((r1 * r2 : ℝ) : ℂ) * z := by
    have h1 : B 0 1 = (r1 : ℂ) * u1 := by
      simp only [u1]; field_simp [(show (r1 : ℂ) ≠ 0 by exact_mod_cast hr1_pos.ne')]
    have h2 : B 2 0 = (r2 : ℂ) * starRingEnd ℂ u2 := by
      rw [h20]; simp only [u2, map_div₀, Complex.conj_ofReal]
      field_simp [(show (r2 : ℂ) ≠ 0 by exact_mod_cast hr2_pos.ne')]
    rw [h1, h2]
    push_cast
    dsimp [z]
    ring
  have hz_norm : Complex.normSq z = yEntry B 1 2 := by
    simp only [z, map_mul, Complex.normSq_conj, hu1_norm, hu2_norm, one_mul, mul_one, yEntry]
  -- Now write `z = r1 * r2 + (a + i b)` where `s = z - r1 * r2` is the Schur-complement off-diagonal entry!
  let a : ℝ := z.re - r1 * r2
  let b : ℝ := z.im
  -- From `det B ≥ 0`, we get the Schur-complement bound `a² + b² ≤ (1 - x)(1 - y)`!
  have hschur : a ^ 2 + b ^ 2 ≤ (1 - x) * (1 - y) := by
    have hdet := det_fin3_corr hB.isHermitian hdiag
    have hdet_nn : 0 ≤ (B.det).re := (Complex.le_def.mp hB.det_nonneg).1
    have hT3 : T3 B = 2 * r1 * r2 * (a + r1 * r2) := by
      simp only [T3, hprod_z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a]
      ring
    have hy12 : yEntry B 1 2 = (a + r1 * r2) ^ 2 + b ^ 2 := by
      rw [← hz_norm, Complex.normSq_apply]
      dsimp [a, b]; ring
    dsimp [S3] at hdet
    rw [← hx_eq, ← hy_eq, hy12, hT3] at hdet
    have hx_r : x = r1 ^ 2 := rfl
    have hy_r : y = r2 ^ 2 := rfl
    nlinarith
  -- Now substitute into the target expression!
  have hT3_eq : T3 B = 2 * r1 * r2 * (a + r1 * r2) := by
    simp only [T3, hprod_z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a]
    ring
  have hIm_eq : (B 0 1 * B 1 2 * B 2 0).im = r1 * r2 * b := by
    simp only [hprod_z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, b]
  have hy12_eq : yEntry B 1 2 = (a + r1 * r2) ^ 2 + b ^ 2 := by
    rw [← hz_norm, Complex.normSq_apply]
    dsimp [a, b]; ring
  have htarget_eq :
      4 * (1 + x * y) * (S3 B + (3 / 2 : ℝ) * T3 B + sgn * Real.sqrt 3 * (B 0 1 * B 1 2 * B 2 0).im) =
        4 * (1 + x * y) * (x * y) * ((1 - x) * (1 - y) - a ^ 2 - b ^ 2) +
        (2 * (1 + x * y) * a + 5 * r1 * r2) ^ 2 +
        (2 * (1 + x * y) * b + sgn * Real.sqrt 3 * r1 * r2) ^ 2 +
        4 * x * (1 - y) ^ 2 + 4 * y * (1 - x) ^ 2 +
        4 * x * y * (x + y) + 4 * x ^ 2 * y ^ 2 * (2 + x * (1 - y) + y) := by
    have hSq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    dsimp [S3]
    rw [← hx_eq, ← hy_eq, hy12_eq, hT3_eq, hIm_eq]
    have hx_r : x = r1 ^ 2 := rfl
    have hy_r : y = r2 ^ 2 := rfl
    have hkey : (sgn * Real.sqrt 3 * r1 * r2) ^ 2 = 3 * x * y := by
      calc (sgn * Real.sqrt 3 * r1 * r2) ^ 2
          = sgn ^ 2 * (Real.sqrt 3 * Real.sqrt 3) * r1 ^ 2 * r2 ^ 2 := by ring
        _ = 1 * 3 * x * y := by rw [hsgn, hSq3, ← hx_r, ← hy_r]
        _ = 3 * x * y := by ring
    calc 4 * (1 + x * y) * (x + ((a + r1 * r2) ^ 2 + b ^ 2) + y +
            3 / 2 * (2 * r1 * r2 * (a + r1 * r2)) + sgn * Real.sqrt 3 * (r1 * r2 * b))
        = 4 * (1 + x * y) * (x * y) * ((1 - x) * (1 - y) - a ^ 2 - b ^ 2) +
          (2 * (1 + x * y) * a + 5 * r1 * r2) ^ 2 +
          ((2 * (1 + x * y) * b + sgn * Real.sqrt 3 * r1 * r2) ^ 2 - (sgn * Real.sqrt 3 * r1 * r2) ^ 2) +
          3 * x * y +
          4 * x * (1 - y) ^ 2 + 4 * y * (1 - x) ^ 2 +
          4 * x * y * (x + y) + 4 * x ^ 2 * y ^ 2 * (2 + x * (1 - y) + y) +
          (16 * (1 + x * y) - 25) * (r1 ^ 2 * r2 ^ 2 - x * y) +
          (-16 * (1 + x * y) + 25) * (r1 ^ 2 * r2 ^ 2 - x * y) := by
            rw [hx_r, hy_r]; ring
      _ = 4 * (1 + x * y) * (x * y) * ((1 - x) * (1 - y) - a ^ 2 - b ^ 2) +
          (2 * (1 + x * y) * a + 5 * r1 * r2) ^ 2 +
          (2 * (1 + x * y) * b + sgn * Real.sqrt 3 * r1 * r2) ^ 2 +
          4 * x * (1 - y) ^ 2 + 4 * y * (1 - x) ^ 2 +
          4 * x * y * (x + y) + 4 * x ^ 2 * y ^ 2 * (2 + x * (1 - y) + y) := by
            rw [hkey]; ring
  have hrhs_nn : 0 ≤ 4 * (1 + x * y) * (S3 B + (3 / 2 : ℝ) * T3 B + sgn * Real.sqrt 3 * (B 0 1 * B 1 2 * B 2 0).im) := by
    rw [htarget_eq]
    have h1my : 0 ≤ 1 - y := by linarith
    have h1 : 0 ≤ 4 * (1 + x * y) * (x * y) * ((1 - x) * (1 - y) - a ^ 2 - b ^ 2) :=
      mul_nonneg (by positivity) (by linarith [hschur])
    have h2 : 0 ≤ (2 * (1 + x * y) * a + 5 * r1 * r2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (2 * (1 + x * y) * b + sgn * Real.sqrt 3 * r1 * r2) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ 4 * x * (1 - y) ^ 2 := by positivity
    have h5 : 0 ≤ 4 * y * (1 - x) ^ 2 := by positivity
    have h6 : 0 ≤ 4 * x * y * (x + y) := by positivity
    have h7 : 0 ≤ 4 * x ^ 2 * y ^ 2 * (2 + x * (1 - y) + y) := by positivity
    linarith
  have hpos : 0 < 4 * (1 + x * y) := by positivity
  exact nonneg_of_mul_nonneg_right hrhs_nn hpos

/-! #### 3. Complete Order-3 Master Theorem (ALL Subgroups `H ≤ S_3`, ALL Irreducible Characters) -/

/-- Helper: every element of a group of order 1, 2, 3, or 6 inside `S_3` has `|χ(σ)| ≤ d`,
and for `S_3` itself the 3 irreducible characters are `1`, `sgn`, and `[2, 1]`. -/
lemma order3_all_H_corr
    (H : Subgroup (Equiv.Perm (Fin 3)))
    {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant H (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  classical
  have hd_pos : 0 < d := hρ.pos_deg
  -- Classify `H ≤ S_3` by whether `H` contains a 3-cycle (`c3Gen` or `c3Gen⁻¹`, which generate `C3Subgroup`)!
  -- Notice: if `c3Gen ∉ H`, then `H` contains NO 3-cycle (since `c3Gen⁻¹ = c3Gen^2`, so `c3Gen⁻¹ ∈ H ↔ c3Gen ∈ H`)!
  -- Thus EVERY non-identity element of `H` is a transposition, and two distinct transpositions multiply to a 3-cycle!
  -- Therefore EITHER `H` fixes a point `k : Fin 3` (intransitive -> reduces to Order 2 via Lieb `(1, 2)`!),
  -- OR `C3Subgroup ≤ H` (so `H = C3Subgroup` or `H = ⊤`)!
  have hS3_decomp :
      (∃ k : Fin 3, ∀ σ ∈ H, σ k = k) ∨ H = C3Subgroup ∨ H = ⊤ := by
    by_cases hc : c3Gen ∈ H
    · have hC3_le : C3Subgroup ≤ H := Subgroup.zpowers_le.mpr hc
      by_cases htop : H = ⊤
      · exact Or.inr (Or.inr htop)
      · right; left
        apply le_antisymm _ hC3_le
        intro σ hσ
        by_contra hnot
        apply htop
        rw [eq_top_iff]
        intro τ _
        -- `H` contains `C3Subgroup` (size 3) and `σ ∉ C3Subgroup`, so `H` has all 6 elements of `S_3`!
        have hS3_all : ∀ x y : Equiv.Perm (Fin 3), x ∉ ({1, c3Gen, c3Gen * c3Gen} : Finset _) →
            y ∈ ({1, c3Gen, c3Gen * c3Gen} : Finset _) ∨
            y = x ∨ y = c3Gen * x ∨ y = c3Gen * c3Gen * x := by decide
        have hσ_not : σ ∉ ({1, c3Gen, c3Gen * c3Gen} : Finset _) := by
          intro hmem
          apply hnot
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact Subgroup.one_mem _
          · exact Subgroup.mem_zpowers c3Gen
          · exact Subgroup.mul_mem _ (Subgroup.mem_zpowers c3Gen) (Subgroup.mem_zpowers c3Gen)
        rcases hS3_all σ τ hσ_not with h1 | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl
          · exact Subgroup.one_mem _
          · exact hc
          · exact Subgroup.mul_mem _ hc hc
        · exact hσ
        · exact Subgroup.mul_mem _ hc hσ
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hc hc) hσ
    · -- `c3Gen ∉ H`, so `H` cannot contain two distinct transpositions -> `H` fixes a point!
      left
      by_contra hnofix
      push Not at hnofix
      -- For every `k : Fin 3`, there is `σ ∈ H` with `σ k ≠ k`.
      -- Since `c3Gen ∉ H`, also `c3Gen⁻¹ ∉ H`, so every non-identity element of `H` is one of the 3 transpositions!
      have hc_inv : c3Gen⁻¹ ∉ H := fun h => hc (by simpa using Subgroup.inv_mem H h)
      have honly_swaps : ∀ σ ∈ H, σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 := by
        intro σ hσ
        have h6_all : ∀ τ : Equiv.Perm (Fin 3), τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 ∨
            τ = c3Gen ∨ τ = c3Gen⁻¹ := by decide
        rcases h6_all σ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hσ hc
        · exact absurd hσ hc_inv
      -- Pick element moving `0`, element moving `1`, element moving `2`: must include at least 2 distinct swaps!
      obtain ⟨s2, hs2, hmov2⟩ := hnofix 2
      obtain ⟨s0, hs0, hmov0⟩ := hnofix 0
      rcases honly_swaps s2 hs2 with rfl | rfl | rfl | rfl
      · exact hmov2 rfl
      · exact hmov2 (by decide)
      · -- `swap 1 2 ∈ H`
        rcases honly_swaps s0 hs0 with rfl | rfl | rfl | rfl
        · exact hmov0 rfl
        · -- `swap 0 1 ∈ H` and `swap 1 2 ∈ H` -> `c3Gen = swap 0 1 * swap 1 2 ∈ H`!
          exact hc (Subgroup.mul_mem H hs0 hs2)
        · exact hmov0 (by decide)
        · -- `swap 0 2 ∈ H` and `swap 1 2 ∈ H` -> `c3Gen = swap 1 2 * swap 0 2 ∈ H`!
          have : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 2 = c3Gen := by decide
          rw [← this] at hc
          exact hc (Subgroup.mul_mem H hs2 hs0)
      · -- `swap 0 2 ∈ H`; pick element moving `1`!
        obtain ⟨s1, hs1, hmov1⟩ := hnofix 1
        rcases honly_swaps s1 hs1 with rfl | rfl | rfl | rfl
        · exact hmov1 rfl
        · have : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = c3Gen := by decide
          rw [← this] at hc
          exact hc (Subgroup.mul_mem H hs2 hs1)
        · have : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 2 = c3Gen := by decide
          rw [← this] at hc
          exact hc (Subgroup.mul_mem H hs1 hs2)
        · exact hmov1 (by decide)
  rcases hS3_decomp with ⟨k, hfix⟩ | hC3 | hTop
  · -- Case 1: `H` fixes `k : Fin 3` -> restrict to `Fin 2` via `k.succAbove` and apply `lieb_general_subgroup_order_two` + `lieb_split_one_any`!
    have hmove : ∀ (σ : H) (i : Fin 2), σ.1 (k.succAbove i) ≠ k := fun σ i h =>
      Fin.succAbove_ne k i (σ.1.injective (h.trans (hfix σ.1 σ.2).symm))
    have hmove_inv : ∀ (σ : H) (i : Fin 2), σ.1.symm (k.succAbove i) ≠ k := fun σ i h => by
      have : k.succAbove i = σ.1 k :=
        (Equiv.apply_symm_apply σ.1 (k.succAbove i)).symm.trans (congrArg σ.1 h)
      exact Fin.succAbove_ne k i (this.trans (hfix σ.1 σ.2))
    let fwd (σ : H) (i : Fin 2) : Fin 2 := Classical.choose (Fin.exists_succAbove_eq (hmove σ i))
    let bwd (σ : H) (i : Fin 2) : Fin 2 := Classical.choose (Fin.exists_succAbove_eq (hmove_inv σ i))
    have hfwd : ∀ (σ : H) (i : Fin 2), k.succAbove (fwd σ i) = σ.1 (k.succAbove i) :=
      fun σ i => Classical.choose_spec (Fin.exists_succAbove_eq (hmove σ i))
    have hbwd : ∀ (σ : H) (i : Fin 2), k.succAbove (bwd σ i) = σ.1.symm (k.succAbove i) :=
      fun σ i => Classical.choose_spec (Fin.exists_succAbove_eq (hmove_inv σ i))
    let restrict : H →* Equiv.Perm (Fin 2) :=
      { toFun := fun σ =>
          { toFun := fwd σ
            invFun := bwd σ
            left_inv := fun i => Fin.succAbove_right_injective (p := k) (by rw [hbwd, hfwd, Equiv.symm_apply_apply])
            right_inv := fun i => Fin.succAbove_right_injective (p := k) (by rw [hfwd, hbwd, Equiv.apply_symm_apply]) }
        map_one' := by
          ext i
          exact congrArg Fin.val (Fin.succAbove_right_injective (p := k) (by simpa using hfwd 1 i))
        map_mul' := fun σ τ => by
          ext i
          exact congrArg Fin.val (Fin.succAbove_right_injective (p := k) (by
            change k.succAbove (fwd (σ * τ) i) = k.succAbove (fwd σ (fwd τ i))
            rw [hfwd, hfwd, hfwd]; rfl)) }
    have hrest_inj : Function.Injective restrict := by
      intro σ τ h
      ext x
      by_cases hxk : x = k
      · rw [hxk, hfix σ.1 σ.2, hfix τ.1 τ.2]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
        have hi : fwd σ i = fwd τ i := by
          have := Equiv.congr_fun h i; exact this
        exact congrArg Fin.val ((hfwd σ i).symm.trans ((congrArg k.succAbove hi).trans (hfwd τ i)))
    let H2 : Subgroup (Equiv.Perm (Fin 2)) := restrict.range
    let eH : H2 ≃* H := (MulEquiv.ofBijective restrict.rangeRestrict
      ⟨fun a b hab => hrest_inj (congrArg Subtype.val hab), restrict.rangeRestrict_surjective⟩).symm
    let ρ2 : H2 →* Matrix (Fin d) (Fin d) ℂ := ρ.comp eH.toMonoidHom
    have hρ2 : @IsIrredMatrixRep H2 _ (Subtype.fintype (· ∈ H2)) d ρ2 := by
      have h' := isIrredMatrixRep_comp_equiv eH hρ
      convert h'
    let B2 : Matrix (Fin 2) (Fin 2) ℂ := B.submatrix k.succAbove k.succAbove
    have hB2 : B2.PosSemidef := hB.submatrix k.succAbove
    have h2 := lieb_general_subgroup_order_two H2 ρ2 (by convert hρ2) hB2
    have himm_eq : immanant H (repChar ρ) B = immanant H2 (repChar ρ2) B2 := by
      unfold immanant
      have hsum_eq : ∑ τ : H2, repChar ρ2 τ * ∏ i : Fin 2, B2 i (τ.1 i) =
          ∑ σ : H, repChar ρ σ * ∏ j : Fin 3, B j (σ.1 j) := by
        refine Fintype.sum_equiv eH.toEquiv
          (fun τ : H2 => repChar ρ2 τ * ∏ i : Fin 2, B2 i (τ.1 i))
          (fun σ : H => repChar ρ σ * ∏ j : Fin 3, B j (σ.1 j)) (fun τ => ?_)
        congr 1
        change ∏ i : Fin 2, B2 i (τ.1 i) = ∏ j : Fin 3, B j ((eH τ).1 j)
        rw [Fin.prod_univ_succAbove (fun j => B j ((eH τ).1 j)) k, hfix (eH τ).1 (eH τ).2, hdiag k, one_mul]
        apply Finset.prod_congr rfl; intro i _
        have hτ_eq : restrict (eH τ) = τ.1 := congrArg Subtype.val (eH.symm_apply_apply τ)
        have hk_eq : k.succAbove (τ.1 i) = (eH τ).1 (k.succAbove i) := by
          rw [← hτ_eq]; exact hfwd (eH τ) i
        simp only [B2, Matrix.submatrix_apply, hk_eq]
      convert hsum_eq.symm
    have hlieb := lieb_split_one_any hB k
    rw [hdiag k, one_mul] at hlieb
    rw [himm_eq]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  · -- Case 2: `H = C3Subgroup` (cyclic group of order 3, abelian -> `d = 1` and `χ(c3Gen)^3 = 1`!)
    subst hC3
    let g1 : C3Subgroup := ⟨c3Gen, Subgroup.mem_zpowers c3Gen⟩
    let g2 : C3Subgroup := ⟨c3Gen * c3Gen, Subgroup.mul_mem _ (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)⟩
    have hC3_elems : (Finset.univ : Finset C3Subgroup) = {1, g1, g2} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsub : ∀ y ∈ C3Subgroup, y = 1 ∨ y = c3Gen ∨ y = c3Gen * c3Gen := by
        intro y hy
        rw [C3Subgroup, Subgroup.mem_zpowers_iff] at hy
        obtain ⟨m, rfl⟩ := hy
        have hord : c3Gen ^ (3 : ℕ) = 1 := by decide
        have hmod : c3Gen ^ m = c3Gen ^ (m % 3) := by
          have := Int.emod_add_mul_ediv m 3
          conv_lhs => rw [← this, add_comm, _root_.zpow_add, _root_.zpow_mul]
          have h3z : c3Gen ^ (3 : ℤ) = 1 := by exact_mod_cast hord
          rw [h3z, _root_.one_zpow, one_mul]
        rw [hmod]
        have hlt : (m % 3).toNat < 3 := by omega
        have hge : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
        have hcast : m % 3 = ((m % 3).toNat : ℤ) := (Int.toNat_of_nonneg hge).symm
        rw [hcast, zpow_natCast]
        interval_cases (m % 3).toNat
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (pow_one _))
        · exact Or.inr (Or.inr (sq _))
      rcases hsub x hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hne1 : (1 : C3Subgroup) ≠ g1 := fun h => by
      have : (1 : Equiv.Perm (Fin 3)) = c3Gen := congrArg Subtype.val h
      exact absurd this (by decide)
    have hne2 : (1 : C3Subgroup) ≠ g2 := fun h => by
      have : (1 : Equiv.Perm (Fin 3)) = c3Gen * c3Gen := congrArg Subtype.val h
      exact absurd this (by decide)
    have hne12 : g1 ≠ g2 := fun h => by
      have : c3Gen = c3Gen * c3Gen := congrArg Subtype.val h
      exact absurd this (by decide)
    have hcard : Fintype.card C3Subgroup = 3 := by
      rw [← Finset.card_univ, hC3_elems, Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
    have hg2_inv : g2 = g1⁻¹ := by
      apply Subtype.ext; change c3Gen * c3Gen = c3Gen⁻¹; decide
    have hnorm := hρ
    unfold IsIrredMatrixRep at hnorm
    rw [hC3_elems, hcard] at hnorm
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hnorm
    simp only [repChar_one, Complex.normSq_natCast, hg2_inv, repChar_inv, Complex.normSq_conj] at hnorm
    have hd1 : d = 1 := by
      push_cast at hnorm
      have hsq : (d : ℝ) * (d : ℝ) ≤ 3 := by nlinarith [Complex.normSq_nonneg (repChar ρ g1)]
      have hsq_n : d * d ≤ 3 := by exact_mod_cast hsq
      have hlt : d < 2 := by nlinarith
      omega
    subst hd1
    -- Now `ρ g1` is a `1 × 1` matrix `[ζ]` with `ζ^3 = 1`!
    let ζ : ℂ := repChar ρ g1
    have hζ3 : ζ ^ 3 = 1 := by
      have hmat : ρ g1 ^ 3 = 1 := by
        rw [← map_pow]
        have hg3 : g1 ^ 3 = 1 := by apply Subtype.ext; change c3Gen ^ 3 = 1; decide
        rw [hg3, map_one]
      have h00 := congrFun (congrFun hmat 0) 0
      have htr : ζ = (ρ g1) 0 0 := by simp [ζ, repChar, Matrix.trace]
      rw [htr]
      have hpow1 : ∀ (M : Matrix (Fin 1) (Fin 1) ℂ), (M ^ 3) 0 0 = (M 0 0) ^ 3 := by
        intro M; simp [pow_succ, Matrix.mul_apply]
      rwa [hpow1] at h00
    -- Factor `ζ^3 - 1 = (ζ - 1)(ζ^2 + ζ + 1) = 0`: so EITHER `ζ = 1`, OR `ζ.re = -1/2 ∧ ζ.im^2 = 3/4`!
    have hζ_cases : ζ = 1 ∨ (ζ.re = -(1 / 2 : ℝ) ∧ ζ.im ^ 2 = 3 / 4) := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · right
        have hre := congrArg Complex.re h2
        have him := congrArg Complex.im h2
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
          Complex.zero_re, Complex.zero_im, sq, Complex.mul_re, Complex.mul_im] at hre him
        have hre_val : ζ.re = -(1 / 2 : ℝ) := by
          have him' : ζ.im * (2 * ζ.re + 1) = 0 := by linarith
          rcases mul_eq_zero.mp him' with him0 | hre0
          · nlinarith
          · linarith
        refine ⟨hre_val, ?_⟩
        nlinarith
    -- Compute `(immanant C3Subgroup (repChar ρ) B).re` explicitly!
    have himm_c3 : (immanant C3Subgroup (repChar ρ) B).re =
        1 + 2 * (ζ * (B 0 1 * B 1 2 * B 2 0)).re := by
      unfold immanant
      rw [hC3_elems, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      simp only [repChar_one, Nat.cast_one, one_mul, hg2_inv, repChar_inv]
      have hprod1 : ∏ i : Fin 3, B i ((1 : C3Subgroup).1 i) = 1 := by simp [hdiag]
      have hprod_g1 : ∏ i : Fin 3, B i (g1.1 i) = B 0 1 * B 1 2 * B 2 0 := by
        have h1 : g1.1 0 = 1 ∧ g1.1 1 = 2 ∧ g1.1 2 = 0 := by decide
        simp [Fin.prod_univ_three, h1.1, h1.2.1, h1.2.2, mul_assoc]
      have hprod_g2 : ∏ i : Fin 3, B i (g1⁻¹.1 i) = starRingEnd ℂ (B 0 1 * B 1 2 * B 2 0) := by
        have h2 : g1⁻¹.1 0 = 2 ∧ g1⁻¹.1 1 = 0 ∧ g1⁻¹.1 2 = 1 := by
          change c3Gen⁻¹ 0 = 2 ∧ c3Gen⁻¹ 1 = 0 ∧ c3Gen⁻¹ 2 = 1; decide
        have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
          have := congrFun (congrFun hB.isHermitian.eq j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        simp only [Fin.prod_univ_three, h2.1, h2.2.1, h2.2.2, map_mul, ← hHerm]
        ring
      rw [hprod1, hprod_g1, hprod_g2]
      have hconj : starRingEnd ℂ (repChar ρ g1) * starRingEnd ℂ (B 0 1 * B 1 2 * B 2 0) =
          starRingEnd ℂ (ζ * (B 0 1 * B 1 2 * B 2 0)) := by
        simp only [ζ, map_mul]
      rw [hconj]
      simp only [Complex.add_re, Complex.one_re, Complex.conj_re]
      change 1 + ((ζ * (B 0 1 * B 1 2 * B 2 0)).re + (ζ * (B 0 1 * B 1 2 * B 2 0)).re) = _
      ring
    rw [himm_c3, permanent_fin3_corr hB.isHermitian hdiag, Nat.cast_one, one_mul]
    rcases hζ_cases with h1 | ⟨hre, him2⟩
    · -- Trivial character `ζ = 1`: `1 + T3 B ≤ 1 + S3 B + T3 B`!
      rw [h1, one_mul]
      dsimp [S3, T3]
      linarith [yEntry_nonneg B 0 1, yEntry_nonneg B 1 2, yEntry_nonneg B 0 2]
    · -- Non-real character `ζ = ω_3` or `ω_3²`!
      have hSq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have him_cases : ζ.im = Real.sqrt 3 / 2 ∨ ζ.im = -(Real.sqrt 3 / 2) := by
        have hsq : ζ.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by nlinarith [hSq3]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      rcases him_cases with him_pos | him_neg
      · have hcore := order3_c3_omega_core hB hdiag 1 (by norm_num)
        simp only [Complex.mul_re, hre, him_pos, T3] at hcore ⊢
        linarith
      · have hcore := order3_c3_omega_core hB hdiag (-1) (by norm_num)
        simp only [Complex.mul_re, hre, him_neg, T3] at hcore ⊢
        linarith
  · -- Case 3: `H = ⊤` (`S_3` itself: 3 irreps `1`, `sgn`, and `[2, 1]`!)
    subst hTop
    -- Compute `χ(c3Gen)` and `χ(swap 0 1)` directly from `IsIrredMatrixRep ρ`!
    -- `S_3` has 3 conjugacy classes: `{1}` (size 1), 3 transpositions (all conjugate to `swap 0 1`), 2 3-cycles (conjugate to `c3Gen`)!
    let t0 : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩
    let c0 : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨c3Gen, Subgroup.mem_top _⟩
    have hconj_t : ∀ (p : Equiv.Perm (Fin 3)),
        p = Equiv.swap 0 1 ∨ p = Equiv.swap 1 2 ∨ p = Equiv.swap 0 2 →
        repChar ρ ⟨p, Subgroup.mem_top _⟩ = repChar ρ t0 := by
      intro p hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · let g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap 0 2, Subgroup.mem_top _⟩
        have hEq : g * t0 * g⁻¹ = ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ := by
          apply Subtype.ext; change Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2; decide
        rw [← hEq, repChar_conj]
      · let g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩
        have hEq : g * t0 * g⁻¹ = ⟨Equiv.swap 0 2, Subgroup.mem_top _⟩ := by
          apply Subtype.ext; change Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = Equiv.swap 0 2; decide
        rw [← hEq, repChar_conj]
    have hconj_c : repChar ρ ⟨c3Gen⁻¹, Subgroup.mem_top _⟩ = repChar ρ c0 := by
      let g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩
      have hEq : g * c0 * g⁻¹ = ⟨c3Gen⁻¹, Subgroup.mem_top _⟩ := by
        apply Subtype.ext; change Equiv.swap 0 1 * c3Gen * (Equiv.swap 0 1)⁻¹ = c3Gen⁻¹; decide
      rw [← hEq, repChar_conj]
    -- Both `χ(t0)` and `χ(c0)` are REAL because `t0⁻¹ = t0` and `c0⁻¹ ~ c0`!
    have ht_real : (repChar ρ t0).im = 0 := by
      have hinv : t0⁻¹ = t0 := by apply Subtype.ext; change (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1; decide
      have h := repChar_inv ρ t0
      rw [hinv] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him; linarith
    have hc_real : (repChar ρ c0).im = 0 := by
      have h := repChar_inv ρ c0
      have hEq : c0⁻¹ = ⟨c3Gen⁻¹, Subgroup.mem_top _⟩ := rfl
      rw [hEq, hconj_c] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him; linarith
    -- Evaluate `∑_{g ∈ S_3} |χ(g)|² = 6`: `d² + 3 * χ(t0).re² + 2 * χ(c0).re² = 6`!
    have hnorm := hρ
    unfold IsIrredMatrixRep at hnorm
    have hcard6 : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _),
        Fintype.card_perm, Fintype.card_fin]; decide
    rw [hcard6] at hnorm
    let a : ℝ := (repChar ρ t0).re
    let b : ℝ := (repChar ρ c0).re
    have hsum6 : ∀ f : (⊤ : Subgroup (Equiv.Perm (Fin 3))) → ℝ,
        ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))), f g =
          f 1 + f ⟨Equiv.swap 0 1, Subgroup.mem_top _⟩ + f ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ +
          f ⟨Equiv.swap 0 2, Subgroup.mem_top _⟩ + f ⟨c3Gen, Subgroup.mem_top _⟩ +
          f ⟨c3Gen⁻¹, Subgroup.mem_top _⟩ := by
      intro f
      let e : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≃ Equiv.Perm (Fin 3) :=
        Equiv.subtypeUnivEquiv (fun _ => Subgroup.mem_top _)
      rw [Fintype.sum_equiv e f (fun σ => f ⟨σ, Subgroup.mem_top _⟩) (fun _ => rfl)]
      let L6 : List (Equiv.Perm (Fin 3)) :=
          [1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, c3Gen, c3Gen⁻¹]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = L6.toFinset := by decide
      have hnd : L6.Nodup := by decide
      rw [huniv, List.sum_toFinset _ hnd]
      simp only [L6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      change f 1 + (f ⟨Equiv.swap 0 1, _⟩ + (f ⟨Equiv.swap 1 2, _⟩ + (f ⟨Equiv.swap 0 2, _⟩ + (f ⟨c3Gen, _⟩ + (f ⟨c3Gen⁻¹, _⟩ + 0))))) = _
      ring
    rw [hsum6] at hnorm
    simp only [repChar_one, Complex.normSq_natCast, hconj_t _ (Or.inl rfl),
      hconj_t _ (Or.inr (Or.inl rfl)), hconj_t _ (Or.inr (Or.inr rfl)), hconj_c] at hnorm
    have hna : Complex.normSq (repChar ρ t0) = a ^ 2 := by
      simp [Complex.normSq_apply, a, ht_real, sq]
    have hnb : Complex.normSq (repChar ρ c0) = b ^ 2 := by
      simp [Complex.normSq_apply, b, hc_real, sq]
    rw [hna, hnb] at hnorm
    -- Thus `(d : ℝ)^2 + 3 * a^2 + 2 * b^2 = 6`!
    -- Also `d ∈ {1, 2}` (since `d ≥ 1` and `d² ≤ 6`)!
    have hd_cases : d = 1 ∨ d = 2 := by
      push_cast at hnorm
      have hsq_r : (d : ℝ) * (d : ℝ) ≤ 6 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hsq : d * d ≤ 6 := by exact_mod_cast hsq_r
      have hlt : d < 3 := by nlinarith
      omega
    -- Compute `(immanant ⊤ (repChar ρ) B).re = d + a * S3 B + b * T3 B`!
    have himm_s3 : (immanant (⊤ : Subgroup (Equiv.Perm (Fin 3))) (repChar ρ) B).re =
        (d : ℝ) + a * S3 B + b * T3 B := by
      unfold immanant
      rw [Complex.re_sum, hsum6]
      simp only [repChar_one, hconj_t _ (Or.inl rfl), hconj_t _ (Or.inr (Or.inl rfl)),
        hconj_t _ (Or.inr (Or.inr rfl)), hconj_c]
      have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
        have := congrFun (congrFun hB.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hp1 : ∏ i : Fin 3, B i ((1 : Equiv.Perm (Fin 3)) i) = 1 := by simp [hdiag]
      have hp01 : ∏ i : Fin 3, B i (Equiv.swap (0 : Fin 3) 1 i) = ((yEntry B 0 1 : ℝ) : ℂ) := by
        have h : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧ Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        simp [Fin.prod_univ_three, h.1, h.2.1, h.2.2, hdiag, hHerm 0 1, yEntry, Complex.mul_conj]
      have hp12 : ∏ i : Fin 3, B i (Equiv.swap (1 : Fin 3) 2 i) = ((yEntry B 1 2 : ℝ) : ℂ) := by
        have h : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧ Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
        simp [Fin.prod_univ_three, h.1, h.2.1, h.2.2, hdiag, hHerm 1 2, yEntry, Complex.mul_conj]
      have hp02 : ∏ i : Fin 3, B i (Equiv.swap (0 : Fin 3) 2 i) = ((yEntry B 0 2 : ℝ) : ℂ) := by
        have h : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧ Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
        simp [Fin.prod_univ_three, h.1, h.2.1, h.2.2, hdiag, hHerm 0 2, yEntry, Complex.mul_conj]
      have hpc1 : ∏ i : Fin 3, B i (c3Gen i) = B 0 1 * B 1 2 * B 2 0 := by
        have h : c3Gen 0 = 1 ∧ c3Gen 1 = 2 ∧ c3Gen 2 = 0 := by decide
        simp [Fin.prod_univ_three, h.1, h.2.1, h.2.2, mul_assoc]
      have hpc2 : ∏ i : Fin 3, B i (c3Gen⁻¹ i) = starRingEnd ℂ (B 0 1 * B 1 2 * B 2 0) := by
        have h : c3Gen⁻¹ 0 = 2 ∧ c3Gen⁻¹ 1 = 0 ∧ c3Gen⁻¹ 2 = 1 := by decide
        simp only [Fin.prod_univ_three, h.1, h.2.1, h.2.2, map_mul, ← hHerm]; ring
      change ((d : ℂ) * ∏ i : Fin 3, B i ((1 : Equiv.Perm (Fin 3)) i)).re +
        (repChar ρ t0 * ∏ i : Fin 3, B i (Equiv.swap 0 1 i)).re +
        (repChar ρ t0 * ∏ i : Fin 3, B i (Equiv.swap 1 2 i)).re +
        (repChar ρ t0 * ∏ i : Fin 3, B i (Equiv.swap 0 2 i)).re +
        (repChar ρ c0 * ∏ i : Fin 3, B i (c3Gen i)).re +
        (repChar ρ c0 * ∏ i : Fin 3, B i (c3Gen⁻¹ i)).re = _
      rw [hp1, hp01, hp12, hp02, hpc1, hpc2]
      simp only [mul_one, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.conj_re, Complex.conj_im, ht_real, hc_real, zero_mul, S3, T3, a, b]
      ring
    rw [himm_s3, permanent_fin3_corr hB.isHermitian hdiag]
    have hbounds := sharp_fin3_bounds hB hdiag
    have hS_nn : 0 ≤ S3 B := by
      dsimp [S3]; linarith [yEntry_nonneg B 0 1, yEntry_nonneg B 1 2, yEntry_nonneg B 0 2]
    rcases hd_cases with rfl | rfl
    · -- `d = 1`: `3 a² + 2 b² = 5`, AND `ρ t0` is 1×1 with `(ρ t0)^2 = 1` so `a ∈ {1, -1}` -> `b² = 1` -> `b = 1` (since `c3Gen` is a square/commutator!)
      have ha2 : a ^ 2 = 1 := by
        have ht2 : ρ t0 ^ 2 = 1 := by
          rw [← map_pow]
          have : t0 ^ 2 = 1 := by apply Subtype.ext; change Equiv.swap (0 : Fin 3) 1 ^ 2 = 1; decide
          rw [this, map_one]
        have h00 := congrFun (congrFun ht2 0) 0
        have htr : repChar ρ t0 = (ρ t0) 0 0 := by simp [repChar, Matrix.trace]
        have hsq : ((ρ t0) 0 0) ^ 2 = 1 := by simpa [sq, Matrix.mul_apply] using h00
        rw [← htr] at hsq
        have hre := congrArg Complex.re hsq
        simp only [sq, Complex.mul_re, ht_real, mul_zero, sub_zero, Complex.one_re] at hre
        dsimp [a]; nlinarith
      have hb1 : b = 1 := by
        -- `c3Gen = swap 0 1 * swap 1 2`, and `ρ(swap 0 1) = ρ(swap 1 2)` in 1D rep, so `b = a * a = 1`!
        have hc_eq : c0 = t0 * ⟨Equiv.swap 1 2, Subgroup.mem_top _⟩ := by
          apply Subtype.ext; rfl
        have htr_mul : ∀ x y : (⊤ : Subgroup (Equiv.Perm (Fin 3))),
            repChar ρ (x * y) = repChar ρ x * repChar ρ y := fun x y => by
          simp [repChar, map_mul, Matrix.trace, Matrix.mul_apply]
        have hb_eq : repChar ρ c0 = repChar ρ t0 * repChar ρ t0 := by
          rw [hc_eq, htr_mul, hconj_t _ (Or.inr (Or.inl rfl))]
        have hre := congrArg Complex.re hb_eq
        simp only [Complex.mul_re, ht_real, mul_zero, sub_zero] at hre
        dsimp [b]; nlinarith [ha2]
      have ha_le : a ≤ 1 := by nlinarith
      push_cast; nlinarith [hS_nn]
    · -- `d = 2`: `4 + 3 a² + 2 b² = 6`, so `3 a² + 2 b² = 2`!
      -- Moreover, `a` and `b` are integers (or even WITHOUT integrality, notice `|a| ≤ √(2/3) < 1`, `|b| ≤ 1`,
      -- wait: at `a = 0, b = -1`: `2 - T3 ≤ 2 + 2 S3 + 2 T3 ↔ 0 ≤ 2 S3 + 3 T3`, which holds by `T3 ≥ -S3/3`!
      -- Even for ANY real `(a, b)` with `3 a² + 2 b² = 2`!! CHECK THAT!!
      -- We want `(2 - a) S3 + (2 - b) T3 ≥ 0`!
      -- Since `3 a² + 2 b² = 2`, we have `a ≤ 1` (in fact `a² ≤ 2/3 < 1`) and `b ∈ [-1, 1]`!
      -- Thus `2 - a ≥ 1` and `2 - b ∈ [1, 3]`!
      -- And from `sharp_fin3_bounds`, `T3 ≥ -(1/3) S3`, so `(2 - a) S3 + (2 - b) T3 ≥ (2 - a - (2 - b)/3) S3`!
      -- Check `2 - a - (2 - b)/3 = (4 - 3 a + b) / 3 ≥ (4 - 3*1 + (-1)) / 3 = 0`!!
      -- WAIT A SECOND!! `3 a² + 2 b² = 2` IMPLIES `3 a - b ≤ √(3*3 + 1/2 * ?) = √(19/2) < 4`!!
      -- Check Cauchy-Schwarz: `(3 a - b)² = (√3 a * √3 + √2 b * (-1/√2))² ≤ (3 a² + 2 b²)(3 + 1/2) = 2 * 7/2 = 7 < 16`!!
      -- SO `3 a - b < 4` FOR EVERY REAL `(a, b)` ON THE ELLIPSE `3 a² + 2 b² = 2`!!
      have hell : 3 * a ^ 2 + 2 * b ^ 2 = 2 := by push_cast at hnorm; linarith
      have h2mb : 0 ≤ 2 - b := by nlinarith
      have h3ab : 3 * a - b ≤ 4 := by
        have hcs : (3 * a - b) ^ 2 ≤ 7 := by
          have : 7 * (3 * a ^ 2 + 2 * b ^ 2) - 2 * (3 * a - b) ^ 2 = 3 * (a + 2 * b) ^ 2 := by ring
          nlinarith [sq_nonneg (a + 2 * b)]
        nlinarith
      have hT3_bd := hbounds.2.2.1
      push_cast
      nlinarith [hS_nn, hT3_bd]

/-- Complete Order-3 Master Theorem: for EVERY subgroup `H ≤ S_3`, EVERY irreducible complex
matrix representation `ρ : H →* M_d(ℂ)`, and EVERY `3 × 3` complex Hermitian PSD matrix `A`,
`d_{χ_ρ}^H(A) ≤ d * per(A)`. -/
theorem lieb_general_subgroup_order_three
    (H : Subgroup (Equiv.Perm (Fin 3)))
    {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.PosSemidef) :
    (immanant H (repChar ρ) A).re ≤ (d : ℝ) * (permanent A).re := by
  have hd_pos : 0 < d := hρ.pos_deg
  suffices hcorr : ∀ B : Matrix (Fin 3) (Fin 3) ℂ, B.PosSemidef → (∀ i, B i i = 1) →
      (immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) B).re ≤ (permanent B).re by
    have hmain := reduce_to_correlation H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) hA hcorr
    have himm : immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) A =
        ((d : ℂ)⁻¹) * immanant H (repChar ρ) A := by
      classical
      unfold immanant; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
    rw [himm] at hmain
    have hre : (((d : ℂ)⁻¹) * immanant H (repChar ρ) A).re = (d : ℝ)⁻¹ * (immanant H (repChar ρ) A).re := by
      rw [show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      simp [Complex.mul_re]
    rw [hre] at hmain
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have := mul_le_mul_of_nonneg_left hmain (le_of_lt hd_r)
    rwa [← mul_assoc, mul_inv_cancel₀ hd_r.ne', one_mul] at this
  intro B hB hdiag
  have h1 := order3_all_H_corr H ρ hρ hB hdiag
  have himm : immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) B =
      ((d : ℂ)⁻¹) * immanant H (repChar ρ) B := by
    classical
    unfold immanant; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
  rw [himm]
  have hre : (((d : ℂ)⁻¹) * immanant H (repChar ρ) B).re = (d : ℝ)⁻¹ * (immanant H (repChar ρ) B).re := by
    rw [show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    simp [Complex.mul_re]
  rw [hre]
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hd_r))
  rwa [← mul_assoc, inv_mul_cancel₀ hd_r.ne', one_mul] at this

end LiebSubgroup
