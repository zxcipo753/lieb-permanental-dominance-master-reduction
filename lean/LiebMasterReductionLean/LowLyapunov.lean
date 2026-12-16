module

public import LiebMasterReductionLean.LowMatching

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d : ℕ}

def conjMat (M : Square d) : Square d := M.map star

theorem conjMat_conjTranspose (M : Square d) : (conjMat M)ᴴ = conjMat Mᴴ := by
  ext i j; simp [conjMat, conjTranspose_apply]

theorem conjMat_isHermitian {M : Square d} (h : M.IsHermitian) : (conjMat M).IsHermitian := by
  change (conjMat M)ᴴ = conjMat M
  rw [conjMat_conjTranspose, h.eq]

theorem conjMat_mul (A B : Square d) : conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp [conjMat, Matrix.mul_apply]

theorem conjMat_diagReal (e : Fin d → ℝ) : conjMat (diagReal e) = diagReal e := by
  ext i j
  by_cases h : i = j <;> simp [conjMat, diagReal, h]

theorem conjMat_add (A B : Square d) : conjMat (A + B) = conjMat A + conjMat B := by
  ext i j; simp [conjMat]

theorem conjMat_smul (r : ℝ) (A : Square d) :
    conjMat ((r : ℂ) • A) = (r : ℂ) • conjMat A := by
  ext i j; simp [conjMat]

theorem diagReal_isHermitian (e : Fin d → ℝ) : (diagReal e).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [diagReal, conjTranspose_apply, h, eq_comm]

def lyapH (e : Fin d → ℝ) (K : Square d) : Square d :=
  Matrix.of fun a b => (2 : ℂ) * (K * diagReal e * K) a b / ((e a + e b : ℝ) : ℂ)

theorem lyapH_eq {e : Fin d → ℝ} (he : ∀ a, 0 < e a) (K : Square d) :
    diagReal e * lyapH e K + lyapH e K * diagReal e = (2 : ℂ) • (K * diagReal e * K) := by
  ext a b
  have hne : ((e a + e b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos (he a) (he b)).ne'
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lyapH, diagReal, diagonal_mul,
    mul_diagonal, of_apply]
  change (e a : ℂ) * (2 * (K * diagReal e * K) a b / ((e a + e b : ℝ) : ℂ)) +
      (2 * (K * diagReal e * K) a b / ((e a + e b : ℝ) : ℂ)) * (e b : ℂ) =
    2 * (K * diagReal e * K) a b
  field_simp [hne]
  push_cast
  ring

theorem lyapH_conj (e : Fin d → ℝ) (K : Square d) :
    conjMat (lyapH e K) = lyapH e (conjMat K) := by
  have hm : conjMat (K * diagReal e * K) = conjMat K * diagReal e * conjMat K := by
    rw [conjMat_mul, conjMat_mul, conjMat_diagReal]
  ext a b
  have h := congrArg (fun M : Square d => M a b) hm
  simp only [conjMat, lyapH, map_apply, of_apply] at h ⊢
  rw [Complex.star_def, map_div₀, map_mul, ← Complex.star_def, h]
  simp

def lyapQ (e : Fin d → ℝ) (K X : Square d) : ℝ :=
  (1 / 2 : ℝ) * (lyapH e K * X * Xᴴ).trace.re +
  (1 / 2 : ℝ) * (conjMat (lyapH e K) * Xᴴ * X).trace.re -
  (K * X * conjMat K * Xᴴ).trace.re

theorem trace_re_conj_eq (M : Square d) : (Mᴴ).trace.re = M.trace.re := by
  simp only [Matrix.trace, diag_apply, conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_re]

theorem lyapQ_identity {e : Fin d → ℝ} (he : ∀ a, 0 < e a) {K : Square d} (hK : K.IsHermitian)
    (Y : Square d) :
    lyapQ e K (diagReal e * Y + Y * diagReal e) =
      (∑ a, ∑ b, e a * e b * ‖(K * Y - Y * conjMat K) a b‖ ^ 2) +
      lyapQ e K (diagReal e * Y) + lyapQ e K (Y * diagReal e) := by
  let E := diagReal e
  let H := lyapH e K
  let Kb := conjMat K
  let Hb := conjMat H
  have hE : Eᴴ = E := (diagReal_isHermitian e).eq
  have hK' : Kᴴ = K := hK.eq
  have hKb' : Kbᴴ = Kb := (conjMat_isHermitian hK).eq
  have hlyap : E * H + H * E = (2 : ℂ) • (K * E * K) := lyapH_eq he K
  have hlyapb : E * Hb + Hb * E = (2 : ℂ) • (Kb * E * Kb) := by
    have h1 := congrArg conjMat hlyap
    rw [conjMat_add, conjMat_mul, conjMat_mul, conjMat_diagReal,
      show conjMat ((2 : ℂ) • (K * E * K)) = (2 : ℂ) • (Kb * E * Kb) by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, conjMat_smul, conjMat_mul,
          conjMat_mul, conjMat_diagReal]] at h1
    exact h1
  have hX : (E * Y + Y * E)ᴴ = Yᴴ * E + E * Yᴴ := by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hE]
  -- Left half trace expansion: tr(H * X * Xᴴ)
  have h1 : (H * (E * Y + Y * E) * (E * Y + Y * E)ᴴ).trace =
      (H * (E * Y) * (E * Y)ᴴ).trace + (H * (Y * E) * (Y * E)ᴴ).trace +
      (2 : ℂ) * (K * E * K * Y * E * Yᴴ).trace := by
    rw [hX, conjTranspose_mul, conjTranspose_mul, hE]
    have hexp : H * (E * Y + Y * E) * (Yᴴ * E + E * Yᴴ) =
        H * E * Y * Yᴴ * E + H * E * Y * E * Yᴴ + H * Y * E * Yᴴ * E + H * Y * E * E * Yᴴ := by
      noncomm_ring
    rw [hexp, trace_add, trace_add, trace_add]
    have hmid : (H * E * Y * E * Yᴴ).trace + (H * Y * E * Yᴴ * E).trace =
        (2 : ℂ) * (K * E * K * Y * E * Yᴴ).trace := by
      have hc : (H * Y * E * Yᴴ * E).trace = (E * H * Y * E * Yᴴ).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [hc, ← trace_add, show H * E * Y * E * Yᴴ + E * H * Y * E * Yᴴ =
          (E * H + H * E) * Y * E * Yᴴ by noncomm_ring, hlyap]
      simp only [smul_mul_assoc, trace_smul, smul_eq_mul]
    have ht1 : (H * (E * Y) * (Yᴴ * E)).trace = (H * E * Y * Yᴴ * E).trace := by
      simp only [Matrix.mul_assoc]
    have ht2 : (H * (Y * E) * (E * Yᴴ)).trace = (H * Y * E * E * Yᴴ).trace := by
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2]
    linear_combination hmid
  -- Right half trace expansion: tr(Hb * Xᴴ * X)
  have h2 : (Hb * (E * Y + Y * E)ᴴ * (E * Y + Y * E)).trace =
      (Hb * (E * Y)ᴴ * (E * Y)).trace + (Hb * (Y * E)ᴴ * (Y * E)).trace +
      (2 : ℂ) * (Kb * E * Kb * Yᴴ * E * Y).trace := by
    rw [hX, conjTranspose_mul, conjTranspose_mul, hE]
    have hexp : Hb * (Yᴴ * E + E * Yᴴ) * (E * Y + Y * E) =
        Hb * Yᴴ * E * E * Y + Hb * Yᴴ * E * Y * E + Hb * E * Yᴴ * E * Y + Hb * E * Yᴴ * Y * E := by
      noncomm_ring
    rw [hexp, trace_add, trace_add, trace_add]
    have hmid : (Hb * Yᴴ * E * Y * E).trace + (Hb * E * Yᴴ * E * Y).trace =
        (2 : ℂ) * (Kb * E * Kb * Yᴴ * E * Y).trace := by
      have hc : (Hb * Yᴴ * E * Y * E).trace = (E * Hb * Yᴴ * E * Y).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      rw [hc, ← trace_add, show E * Hb * Yᴴ * E * Y + Hb * E * Yᴴ * E * Y =
          (E * Hb + Hb * E) * Yᴴ * E * Y by noncomm_ring, hlyapb]
      simp only [smul_mul_assoc, trace_smul, smul_eq_mul]
    have ht1 : (Hb * (Yᴴ * E) * (E * Y)).trace = (Hb * Yᴴ * E * E * Y).trace := by
      simp only [Matrix.mul_assoc]
    have ht2 : (Hb * (E * Yᴴ) * (Y * E)).trace = (Hb * E * Yᴴ * Y * E).trace := by
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2]
    linear_combination hmid
  -- Cross term trace expansion: tr(K * X * Kb * Xᴴ)
  have h3 : (K * (E * Y + Y * E) * Kb * (E * Y + Y * E)ᴴ).trace =
      (K * (E * Y) * Kb * (E * Y)ᴴ).trace + (K * (Y * E) * Kb * (Y * E)ᴴ).trace +
      (K * E * Y * Kb * E * Yᴴ).trace + (K * Y * E * Kb * Yᴴ * E).trace := by
    rw [hX, conjTranspose_mul, conjTranspose_mul, hE]
    have hexp : K * (E * Y + Y * E) * Kb * (Yᴴ * E + E * Yᴴ) =
        K * E * Y * Kb * Yᴴ * E + K * E * Y * Kb * E * Yᴴ +
        K * Y * E * Kb * Yᴴ * E + K * Y * E * Kb * E * Yᴴ := by
      noncomm_ring
    rw [hexp, trace_add, trace_add, trace_add]
    have ht1 : (K * (E * Y) * Kb * (Yᴴ * E)).trace = (K * E * Y * Kb * Yᴴ * E).trace := by
      simp only [Matrix.mul_assoc]
    have ht2 : (K * (Y * E) * Kb * (E * Yᴴ)).trace = (K * Y * E * Kb * E * Yᴴ).trace := by
      simp only [Matrix.mul_assoc]
    rw [ht1, ht2]
    ring
  -- Commutator square expansion: ∑ a b, e a * e b * ‖(K * Y - Y * Kb) a b‖^2
  let D := K * Y - Y * Kb
  have hsq : ((∑ a, ∑ b, e a * e b * ‖D a b‖ ^ 2 : ℝ) : ℂ) = (E * D * E * Dᴴ).trace := by
    rw [Matrix.trace]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [E, diagReal, mul_diagonal, diagonal_mul, conjTranspose_apply]
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    ring
  have hsq_exp : (E * D * E * Dᴴ).trace =
      (K * E * K * Y * E * Yᴴ).trace + (Kb * E * Kb * Yᴴ * E * Y).trace -
      (K * E * Y * Kb * E * Yᴴ).trace - (K * Y * E * Kb * Yᴴ * E).trace := by
    have hD : Dᴴ = Yᴴ * K - Kb * Yᴴ := by
      simp only [D, conjTranspose_sub, conjTranspose_mul, hK', hKb']
    rw [show D = K * Y - Y * Kb from rfl, hD]
    have hexp : E * (K * Y - Y * Kb) * E * (Yᴴ * K - Kb * Yᴴ) =
        E * K * Y * E * Yᴴ * K - E * K * Y * E * Kb * Yᴴ -
        E * Y * Kb * E * Yᴴ * K + E * Y * Kb * E * Kb * Yᴴ := by
      noncomm_ring
    rw [hexp, trace_add, trace_sub, trace_sub]
    have t1 : (E * K * Y * E * Yᴴ * K).trace = (K * E * K * Y * E * Yᴴ).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    have t2 : (E * Y * Kb * E * Kb * Yᴴ).trace = (Kb * E * Kb * Yᴴ * E * Y).trace := by
      rw [show E * Y * Kb * E * Kb * Yᴴ = (E * Y) * (Kb * E * Kb * Yᴴ) by simp only [Matrix.mul_assoc],
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have t3 : (E * K * Y * E * Kb * Yᴴ).trace = (K * Y * E * Kb * Yᴴ * E).trace := by
      rw [show E * K * Y * E * Kb * Yᴴ = E * (K * Y * E * Kb * Yᴴ) by simp only [Matrix.mul_assoc],
        trace_mul_comm]
    have t4 : (E * Y * Kb * E * Yᴴ * K).trace = (K * E * Y * Kb * E * Yᴴ).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [t1, t2, t3, t4]
    ring
  have hsq_re : (∑ a, ∑ b, e a * e b * ‖D a b‖ ^ 2) =
      (K * E * K * Y * E * Yᴴ).trace.re + (Kb * E * Kb * Yᴴ * E * Y).trace.re -
      (K * E * Y * Kb * E * Yᴴ).trace.re - (K * Y * E * Kb * Yᴴ * E).trace.re := by
    have hre := congrArg Complex.re (hsq.trans hsq_exp)
    simpa only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] using hre
  have h1_re := congrArg Complex.re h1
  have h2_re := congrArg Complex.re h2
  have h3_re := congrArg Complex.re h3
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at h1_re h2_re h3_re
  simp only [lyapQ]
  change (1 / 2 : ℝ) * (H * (E * Y + Y * E) * (E * Y + Y * E)ᴴ).trace.re +
      (1 / 2 : ℝ) * (Hb * (E * Y + Y * E)ᴴ * (E * Y + Y * E)).trace.re -
      (K * (E * Y + Y * E) * Kb * (E * Y + Y * E)ᴴ).trace.re = _
  rw [h1_re, h2_re, h3_re]
  dsimp only [H, Hb, Kb, E]
  linarith

def normSqMat (X : Square d) : ℝ := ∑ a, ∑ b, ‖X a b‖ ^ 2

theorem lyapQ_smul (e : Fin d → ℝ) (K X : Square d) (r : ℝ) :
    lyapQ e K ((r : ℂ) • X) = r ^ 2 * lyapQ e K X := by
  have hX : ((r : ℂ) • X)ᴴ = (r : ℂ) • Xᴴ := by
    ext i j; simp [conjTranspose_apply]
  have hm2 (A B C : Square d) :
      (A * ((r : ℂ) • B) * ((r : ℂ) • C)).trace.re = r ^ 2 * (A * B * C).trace.re := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
  have hm3 (A B C D : Square d) :
      (A * ((r : ℂ) • B) * C * ((r : ℂ) • D)).trace.re = r ^ 2 * (A * B * C * D).trace.re := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, trace_smul, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
  simp only [lyapQ, hX, hm2, hm3]
  ring

theorem lyapQ_zero (e : Fin d → ℝ) (K : Square d) : lyapQ e K 0 = 0 := by
  simp [lyapQ]

theorem lyapQ_nonneg {e : Fin d → ℝ} (he : ∀ a, 0 < e a) {K : Square d} (hK : K.IsHermitian)
    (X : Square d) : 0 ≤ lyapQ e K X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : X = 0 := by ext i; exact Fin.elim0 i
    rw [h0, lyapQ_zero]
  let toMat : EuclideanSpace ℂ (Fin d × Fin d) → Square d :=
    fun v => Matrix.of fun a b => v.ofLp (a, b)
  have hnorm (v : EuclideanSpace ℂ (Fin d × Fin d)) : normSqMat (toMat v) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hcont_mat : Continuous toMat := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    exact (EuclideanSpace.proj (a, b)).continuous
  have hcont : Continuous (fun v => lyapQ e K (toMat v)) := by
    unfold lyapQ
    have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → EuclideanSpace ℂ (Fin d × Fin d) → ℂ),
        (∀ i, Continuous (g i)) → Continuous (fun v => ∑ i ∈ s, g i v) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a).add ih
    have htr : ∀ f : EuclideanSpace ℂ (Fin d × Fin d) → Square d, Continuous f →
        Continuous (fun v => (f v).trace.re) := fun f hf =>
      Complex.continuous_re.comp (hsum _ _ fun i =>
        ((continuous_apply i).comp ((continuous_apply i).comp hf)))
    have hct : Continuous (fun v => (toMat v)ᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hcont_mat))
    refine ((continuous_const.mul (htr _ ((continuous_const.mul hcont_mat).mul hct))).add
      (continuous_const.mul (htr _ ((continuous_const.mul hct).mul hcont_mat)))).sub
      (htr _ (((continuous_const.mul hcont_mat).mul continuous_const).mul hct))
  let S := Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1
  have hcomp : IsCompact S := isCompact_sphere 0 1
  have hne : S.Nonempty := by
    let p0 : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
    let v0 : EuclideanSpace ℂ (Fin d × Fin d) := WithLp.toLp 2 (Pi.single p0 1)
    refine ⟨v0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖v0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single p0]
      · simp [v0]
      · intro p _ hp; simp [v0, Pi.single_eq_of_ne hp]
      · intro h; exact absurd (Finset.mem_univ p0) h
    nlinarith [norm_nonneg v0]
  obtain ⟨v0, hv0, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  let m := lyapQ e K (toMat v0)
  have hlow : ∀ Z : Square d, m * normSqMat Z ≤ lyapQ e K Z := by
    intro Z
    let w : EuclideanSpace ℂ (Fin d × Fin d) := WithLp.toLp 2 fun p => Z p.1 p.2
    have hwZ : toMat w = Z := by ext a b; rfl
    have hwn : normSqMat Z = ‖w‖ ^ 2 := by rw [← hwZ, hnorm]
    rcases (norm_nonneg w).eq_or_lt with hz | hp
    · have hw0 : w = 0 := norm_eq_zero.mp hz.symm
      have hZ0 : Z = 0 := by rw [← hwZ, hw0]; ext a b; rfl
      rw [hZ0, lyapQ_zero]
      simp [normSqMat]
    · let u : EuclideanSpace ℂ (Fin d × Fin d) := (‖w‖⁻¹ : ℝ) • w
      have huS : u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
      have hmu : m ≤ lyapQ e K (toMat u) := hmin huS
      have htu : toMat u = ((‖w‖⁻¹ : ℝ) : ℂ) • Z := by
        ext a b
        simp [u, toMat, w, Complex.real_smul]
      rw [htu, lyapQ_smul] at hmu
      have hmul := mul_le_mul_of_nonneg_left hmu (sq_nonneg ‖w‖)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul, mul_comm, ← hwn] at hmul
      exact hmul
  suffices hm : 0 ≤ m by
    have hnn : 0 ≤ normSqMat X := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    exact (mul_nonneg hm hnn).trans (hlow X)
  by_contra hlt
  push Not at hlt
  let X0 := toMat v0
  let Y : Square d := Matrix.of fun a b => X0 a b / ((e a + e b : ℝ) : ℂ)
  have hXY : diagReal e * Y + Y * diagReal e = X0 := by
    ext a b
    have hne' : ((e a + e b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos (he a) (he b)).ne'
    rw [Matrix.add_apply, diagReal, diagonal_mul, mul_diagonal]
    simp only [Y, of_apply]
    field_simp [hne']
    push_cast
    ring
  have hid := lyapQ_identity he hK Y
  rw [hXY] at hid
  have hsq_nn : 0 ≤ ∑ a, ∑ b, e a * e b * ‖(K * Y - Y * conjMat K) a b‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (he a).le (he b).le) (sq_nonneg _)
  have hge : m * (normSqMat (diagReal e * Y) + normSqMat (Y * diagReal e)) ≤ m := by
    have h1 := hlow (diagReal e * Y)
    have h2 := hlow (Y * diagReal e)
    change _ ≤ lyapQ e K X0
    linarith
  have hv0_norm : normSqMat X0 = 1 := by
    rw [hnorm]
    have h1 : ‖v0‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv0
    rw [h1]; norm_num
  have hstrict : normSqMat (diagReal e * Y) + normSqMat (Y * diagReal e) < 1 := by
    rw [← hv0_norm, ← hXY]
    have hlhs : normSqMat (diagReal e * Y) + normSqMat (Y * diagReal e) =
        ∑ a, ∑ b, (e a ^ 2 + e b ^ 2) * ‖Y a b‖ ^ 2 := by
      unfold normSqMat
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [diagReal, diagonal_mul, mul_diagonal, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (he a).le, Real.norm_of_nonneg (he b).le]
      ring
    have hrhs : normSqMat (diagReal e * Y + Y * diagReal e) =
        ∑ a, ∑ b, (e a + e b) ^ 2 * ‖Y a b‖ ^ 2 := by
      unfold normSqMat
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.add_apply, diagReal, diagonal_mul, mul_diagonal]
      have hfactor : (e a : ℂ) * Y a b + Y a b * (e b : ℂ) = ((e a + e b : ℝ) : ℂ) * Y a b := by
        push_cast; ring
      rw [hfactor, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (add_pos (he a) (he b)).le, mul_pow]
    rw [hlhs, hrhs]
    have hdiff :
        (∑ a, ∑ b, (e a + e b) ^ 2 * ‖Y a b‖ ^ 2) -
        (∑ a, ∑ b, (e a ^ 2 + e b ^ 2) * ‖Y a b‖ ^ 2) =
        ∑ a, ∑ b, 2 * e a * e b * ‖Y a b‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hex : ∃ a b, Y a b ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : normSqMat (diagReal e * Y + Y * diagReal e) = 0 := by
        rw [hrhs]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        simp [hall a b]
      rw [hXY, hv0_norm] at h0
      norm_num at h0
    obtain ⟨a0, b0, hab⟩ := hex
    have hpos_term : 0 < 2 * e a0 * e b0 * ‖Y a0 b0‖ ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos (he a0)) (he b0)) (sq_pos_of_pos (norm_pos_iff.mpr hab))
    have hpos_sum : 0 < ∑ a, ∑ b, 2 * e a * e b * ‖Y a b‖ ^ 2 := by
      refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (he a).le) (he b).le) (sq_nonneg _))
        ⟨a0, Finset.mem_univ _, Finset.sum_pos' (fun b _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (he a0).le) (he b).le) (sq_nonneg _))
          ⟨b0, Finset.mem_univ _, hpos_term⟩⟩
    linarith
  nlinarith

end Low
end Lieb
