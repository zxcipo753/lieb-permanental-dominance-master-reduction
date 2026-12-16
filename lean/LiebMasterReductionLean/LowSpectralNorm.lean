module

public import LiebMasterReductionLean.LowAffinity
public import LiebMasterReductionLean.LevelOperator

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical Matrix.Norms.L2Operator
namespace Lieb

namespace Low
open Real Set Filter Topology

section SpectralNorm
variable {I : Type} [Fintype I]

def vecNormSq (v : I → ℝ) : ℝ := ∑ i, v i ^ 2

theorem vecNormSq_eq (v : I → ℝ) : vecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem vecNormSq_nonneg (v : I → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSq_eq_zero {v : I → ℝ} (h : vecNormSq v = 0) : v = 0 := by
  funext i
  have hi : v i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

theorem dotProduct_sq_le (u v : I → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ vecNormSq u * vecNormSq v :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

variable [DecidableEq I]

theorem mulVec_normSq_le (M : Matrix I I ℝ) (v : I → ℝ) :
    vecNormSq (M *ᵥ v) ≤ ‖M‖ ^ 2 * vecNormSq v := by
  rw [vecNormSq_eq, vecNormSq_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec v) 2

theorem quad_abs_le_opNorm (M : Matrix I I ℝ) (v : I → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * vecNormSq v := by
  have h1 : (v ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (‖M‖ * vecNormSq v) ^ 2 := by
    have hcs := dotProduct_sq_le v (M *ᵥ v)
    have hmv := mulVec_normSq_le M v
    have h2 := mul_le_mul_of_nonneg_left hmv (vecNormSq_nonneg v)
    linarith [show vecNormSq v * (‖M‖ ^ 2 * vecNormSq v) = (‖M‖ * vecNormSq v) ^ 2 by ring]
  have hnn : 0 ≤ ‖M‖ * vecNormSq v := mul_nonneg (norm_nonneg M) (vecNormSq_nonneg v)
  rw [← sq_abs] at h1
  exact le_of_sq_le_sq h1 hnn

theorem quad_le_opNorm (M : Matrix I I ℝ) (v : I → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ * vecNormSq v :=
  (le_abs_self _).trans (quad_abs_le_opNorm M v)

theorem row_energy_le {M : Matrix I I ℝ} (hs : M.IsSymm) (i : I) :
    ∑ j, M i j ^ 2 ≤ ‖M‖ ^ 2 := by
  let v : I → ℝ := Pi.single i 1
  have hv : vecNormSq v = 1 := by
    unfold vecNormSq
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj; simp [v, Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hmv (j : I) : (M *ᵥ v) j = M i j := by
    rw [mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [v, hs.apply j i]
    · intro k _ hk; simp [v, Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h := mulVec_normSq_le M v
  rw [hv, mul_one] at h
  simpa only [vecNormSq, hmv] using h

theorem submatrix_norm_le {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix I I ℝ} (hs : M.IsSymm) (hn : ∀ i j, 0 ≤ M i j)
    {f : J → I} (hf : Function.Injective f) :
    ‖M.submatrix f f‖ ≤ ‖M‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hrM, hrC⟩ := exists_between hlt
  have hr0 : 0 ≤ r := (norm_nonneg M).trans hrM.le
  have hsC : (M.submatrix f f).IsSymm := hs.submatrix f
  have hnC : ∀ a b, 0 ≤ (M.submatrix f f) a b := fun a b => hn (f a) (f b)
  obtain ⟨v, ⟨j0, hj0⟩, hv, hsub⟩ := Levels.seed hsC hnC hr0 hrC
  let w : I → ℝ := fun i => if h : ∃ j, f j = i then v h.choose else 0
  have hw_f (j : J) : w (f j) = v j := by
    dsimp only [w]
    split_ifs with hex
    · rw [hf hex.choose_spec]
    · exact absurd ⟨j, rfl⟩ hex
  have hw_nn (i : I) : 0 ≤ w i := by
    dsimp only [w]; split_ifs with h
    · exact (hv h.choose).1
    · exact le_rfl
  have hw_pos : ∃ i, 0 < w i := ⟨f j0, by rw [hw_f]; exact hj0⟩
  have hw_sub (i : I) : r * w i ≤ (M *ᵥ w) i := by
    by_cases h : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := h
      rw [hw_f]
      refine (hsub j).trans ?_
      rw [mulVec, dotProduct, mulVec, dotProduct]
      have himg : ∑ k : J, M (f j) (f k) * v k =
          ∑ x ∈ Finset.univ.image f, M (f j) x * w x := by
        rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
        exact Finset.sum_congr rfl fun k _ => by rw [hw_f]
      rw [show (∑ k : J, (M.submatrix f f) j k * v k) = ∑ k : J, M (f j) (f k) * v k from rfl,
        himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (hn _ _) (hw_nn x))
    · have h0 : w i = 0 := by simp [w, h]
      rw [h0, mul_zero]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hn i x) (hw_nn x)
  exact hrM.not_ge (Levels.subeigenvalue hr0 hw_pos hw_nn hw_sub)

def resolvent (C : Matrix I I ℝ) (ℓ : ℝ) : Matrix I I ℝ :=
  (ℓ • (1 : Matrix I I ℝ) - C)⁻¹

theorem sub_isUnit_det {C : Matrix I I ℝ} {ℓ : ℝ} (hℓ : ‖C‖ < ℓ) :
    IsUnit (ℓ • (1 : Matrix I I ℝ) - C).det := by
  have hinj : Function.Injective (ℓ • (1 : Matrix I I ℝ) - C).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have h0 : v ⬝ᵥ ((ℓ • (1 : Matrix I I ℝ) - C) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have h1 : v ⬝ᵥ ((ℓ • (1 : Matrix I I ℝ) - C) *ᵥ v) =
        ℓ * vecNormSq v - v ⬝ᵥ (C *ᵥ v) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hvv : v ⬝ᵥ v = vecNormSq v := by
        unfold dotProduct vecNormSq
        exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm
      rw [hvv]
    have hle := quad_le_opNorm C v
    have hsq : vecNormSq v = 0 := by nlinarith [vecNormSq_nonneg v]
    exact vecNormSq_eq_zero hsq
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  let e : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  let B : Matrix I I ℝ := Matrix.of fun i j => e.symm (Pi.single j 1) i
  have hmul : (ℓ • (1 : Matrix I I ℝ) - C) * B = 1 := by
    ext i j
    have hcomp : ((ℓ • (1 : Matrix I I ℝ) - C) *ᵥ (e.symm (Pi.single j 1))) i =
        (Pi.single j (1 : ℝ) : I → ℝ) i := by
      change (e (e.symm (Pi.single j 1))) i = _
      rw [e.apply_symm_apply]
    calc ((ℓ • (1 : Matrix I I ℝ) - C) * B) i j
        = ((ℓ • (1 : Matrix I I ℝ) - C) *ᵥ (e.symm (Pi.single j 1))) i := rfl
      _ = (Pi.single j (1 : ℝ) : I → ℝ) i := hcomp
      _ = (1 : Matrix I I ℝ) i j := by
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hdet : (ℓ • (1 : Matrix I I ℝ) - C).det * B.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

theorem mul_resolvent {C : Matrix I I ℝ} {ℓ : ℝ} (hℓ : ‖C‖ < ℓ) :
    (ℓ • (1 : Matrix I I ℝ) - C) * resolvent C ℓ = 1 :=
  Matrix.mul_nonsing_inv _ (sub_isUnit_det hℓ)

theorem resolvent_mul {C : Matrix I I ℝ} {ℓ : ℝ} (hℓ : ‖C‖ < ℓ) :
    resolvent C ℓ * (ℓ • (1 : Matrix I I ℝ) - C) = 1 :=
  Matrix.nonsing_inv_mul _ (sub_isUnit_det hℓ)

theorem resolvent_symm {C : Matrix I I ℝ} (hs : C.IsSymm) {ℓ : ℝ} (hℓ : ‖C‖ < ℓ) :
    (resolvent C ℓ).IsSymm := by
  have hsub : (ℓ • (1 : Matrix I I ℝ) - C)ᵀ = ℓ • (1 : Matrix I I ℝ) - C := by
    rw [transpose_sub, transpose_smul, transpose_one, hs.eq]
  change (resolvent C ℓ)ᵀ = resolvent C ℓ
  have h1 : (ℓ • (1 : Matrix I I ℝ) - C) * (resolvent C ℓ)ᵀ = 1 := by
    have := congrArg Matrix.transpose (resolvent_mul hℓ)
    rwa [transpose_mul, transpose_one, hsub] at this
  calc (resolvent C ℓ)ᵀ = 1 * (resolvent C ℓ)ᵀ := (Matrix.one_mul _).symm
    _ = (resolvent C ℓ * (ℓ • 1 - C)) * (resolvent C ℓ)ᵀ := by rw [resolvent_mul hℓ]
    _ = resolvent C ℓ * ((ℓ • 1 - C) * (resolvent C ℓ)ᵀ) := Matrix.mul_assoc _ _ _
    _ = resolvent C ℓ := by rw [h1, Matrix.mul_one]

theorem pow_mulVec_normSq_le (M : Matrix I I ℝ) (m : ℕ) (v : I → ℝ) :
    vecNormSq ((M ^ m) *ᵥ v) ≤ (‖M‖ ^ 2) ^ m * vecNormSq v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ']
    refine (mulVec_normSq_le M _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

theorem pow_entry_tendsto_zero {A : Matrix I I ℝ} (hA : ‖A‖ < 1) (i j : I) :
    Tendsto (fun m : ℕ => (A ^ m) i j) atTop (nhds 0) := by
  have hbd (m : ℕ) : |(A ^ m) i j| ≤ ‖A‖ ^ m := by
    let e : I → ℝ := Pi.single j 1
    have he : vecNormSq e = 1 := by
      unfold vecNormSq
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hval : ((A ^ m) *ᵥ e) i = (A ^ m) i j := by
      rw [mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [e]
      · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hsq : ((A ^ m) i j) ^ 2 ≤ vecNormSq ((A ^ m) *ᵥ e) := by
      rw [← hval]
      exact Finset.single_le_sum (f := fun k => ((A ^ m) *ᵥ e) k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hp := pow_mulVec_normSq_le A m e
    rw [he, mul_one, ← pow_mul, mul_comm 2 m, pow_mul] at hp
    have hle : |(A ^ m) i j| ^ 2 ≤ (‖A‖ ^ m) ^ 2 := by rw [sq_abs]; exact hsq.trans hp
    exact le_of_sq_le_sq hle (pow_nonneg (norm_nonneg A) m)
  have h0 : Tendsto (fun m : ℕ => ‖A‖ ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun m => ?_) h0
  simpa [Real.norm_eq_abs] using hbd m

theorem partial_sum_tendsto {C : Matrix I I ℝ} {ℓ : ℝ} (hℓ : ‖C‖ < ℓ) (i j : I) :
    Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, (ℓ⁻¹ • C) ^ k) i j)
      atTop (nhds (ℓ * resolvent C ℓ i j)) := by
  have hℓp : 0 < ℓ := (norm_nonneg C).trans_lt hℓ
  let A : Matrix I I ℝ := ℓ⁻¹ • C
  have hAnorm : ‖A‖ < 1 := by
    have h1 : ‖A‖ = ℓ⁻¹ * ‖C‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓp.le)]
    rw [h1, inv_mul_lt_iff₀ hℓp, mul_one]
    exact hℓ
  have htel (m : ℕ) : (1 - A) * (∑ k ∈ Finset.range m, A ^ k) = 1 - A ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, sub_mul, Matrix.one_mul, ← pow_succ']
      abel
  have hinv : (ℓ • resolvent C ℓ) * (1 - A) = 1 := by
    have h1 : ℓ • (1 - A) = ℓ • (1 : Matrix I I ℝ) - C := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hℓp.ne', one_smul]
    rw [Matrix.smul_mul, ← Matrix.mul_smul, h1]
    exact resolvent_mul hℓ
  have heq (m : ℕ) : (∑ k ∈ Finset.range m, A ^ k) =
      ℓ • resolvent C ℓ - (ℓ • resolvent C ℓ) * A ^ m := by
    calc (∑ k ∈ Finset.range m, A ^ k)
        = 1 * (∑ k ∈ Finset.range m, A ^ k) := (Matrix.one_mul _).symm
      _ = ((ℓ • resolvent C ℓ) * (1 - A)) * (∑ k ∈ Finset.range m, A ^ k) := by rw [hinv]
      _ = (ℓ • resolvent C ℓ) * ((1 - A) * (∑ k ∈ Finset.range m, A ^ k)) := Matrix.mul_assoc _ _ _
      _ = (ℓ • resolvent C ℓ) * (1 - A ^ m) := by rw [htel]
      _ = ℓ • resolvent C ℓ - (ℓ • resolvent C ℓ) * A ^ m := by rw [Matrix.mul_sub, Matrix.mul_one]
  have hentry (m : ℕ) : (∑ k ∈ Finset.range m, A ^ k) i j =
      ℓ * resolvent C ℓ i j - ∑ r : I, (ℓ * resolvent C ℓ i r) * (A ^ m) r j := by
    rw [heq m, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
  have hfun : (fun m : ℕ => (∑ k ∈ Finset.range m, (ℓ⁻¹ • C) ^ k) i j) =
      (fun m : ℕ => ℓ * resolvent C ℓ i j - ∑ r : I, (ℓ * resolvent C ℓ i r) * (A ^ m) r j) :=
    funext hentry
  rw [hfun]
  have hzero : Tendsto (fun m : ℕ => ∑ r : I, (ℓ * resolvent C ℓ i r) * (A ^ m) r j)
      atTop (nhds 0) := by
    suffices ∀ s : Finset I,
        Tendsto (fun m : ℕ => ∑ r ∈ s, (ℓ * resolvent C ℓ i r) * (A ^ m) r j) atTop (nhds 0) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hterm : Tendsto (fun m : ℕ => (ℓ * resolvent C ℓ i a) * (A ^ m) a j) atTop (nhds 0) := by
        simpa using (pow_entry_tendsto_zero hAnorm a j).const_mul (ℓ * resolvent C ℓ i a)
      simpa using hterm.add ih
  simpa using tendsto_const_nhds.sub hzero

theorem pow_nonneg_entry {A : Matrix I I ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : I) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i with
  | zero => by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hA i r) (ih r)

theorem resolvent_nonneg {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) {ℓ : ℝ} (hℓ : ‖C‖ < ℓ)
    (i j : I) : 0 ≤ resolvent C ℓ i j := by
  have hℓp : 0 < ℓ := (norm_nonneg C).trans_lt hℓ
  have hA : ∀ a b, 0 ≤ (ℓ⁻¹ • C) a b := fun a b => mul_nonneg (inv_nonneg.mpr hℓp.le) (hn a b)
  have hge : 0 ≤ ℓ * resolvent C ℓ i j :=
    ge_of_tendsto (partial_sum_tendsto hℓ i j) (Filter.Eventually.of_forall fun m => by
      rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun k _ => pow_nonneg_entry hA k i j)
  exact nonneg_of_mul_nonneg_right hge hℓp

theorem resolvent_diag_ge_one {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) (hC : ‖C‖ < 1) (i : I) :
    1 ≤ resolvent C 1 i i := by
  have ht := partial_sum_tendsto hC i i
  simp only [inv_one, one_smul, one_mul] at ht
  refine ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  rw [Matrix.sum_apply]
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => (C ^ k) i i)
    (fun k _ => pow_nonneg_entry hn k i i) h0
  simpa using hle

theorem resolvent_mono_scale {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j)
    {ℓ : ℝ} (hℓ : ‖C‖ < ℓ) (hℓ1 : ℓ ≤ 1) (i j : I) :
    resolvent C 1 i j ≤ ℓ * resolvent C ℓ i j := by
  have hC1 : ‖C‖ < 1 := hℓ.trans_le hℓ1
  have hℓp : 0 < ℓ := (norm_nonneg C).trans_lt hℓ
  have hpow (k : ℕ) (a b : I) : (C ^ k) a b ≤ ((ℓ⁻¹ • C) ^ k) a b := by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    have h1 : 1 ≤ (ℓ⁻¹) ^ k := one_le_pow₀ ((one_le_inv₀ hℓp).mpr hℓ1)
    exact le_mul_of_one_le_left (pow_nonneg_entry hn k a b) h1
  have h1 := partial_sum_tendsto hC1 i j
  simp only [inv_one, one_smul, one_mul] at h1
  have h2 := partial_sum_tendsto hℓ i j
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun m => ?_)
  dsimp only
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_le_sum fun k _ => hpow k i j

theorem resolvent_quad_le {C : Matrix I I ℝ} (hC : ‖C‖ < 1) (v : I → ℝ) :
    v ⬝ᵥ (resolvent C 1 *ᵥ v) ≤ (1 - ‖C‖)⁻¹ * vecNormSq v := by
  let w := resolvent C 1 *ᵥ v
  have hw : (1 - C) *ᵥ w = v := by
    dsimp only [w]
    rw [mulVec_mulVec]
    have hm := mul_resolvent hC
    rw [one_smul] at hm
    rw [hm, one_mulVec]
  have hlow : (1 - ‖C‖) * vecNormSq w ≤ v ⬝ᵥ w := by
    have h1 : v ⬝ᵥ w = w ⬝ᵥ ((1 - C) *ᵥ w) := by rw [hw, dotProduct_comm]
    rw [h1, sub_mulVec, one_mulVec, dotProduct_sub]
    have hww : w ⬝ᵥ w = vecNormSq w := by
      unfold dotProduct vecNormSq
      exact Finset.sum_congr rfl fun i _ => (sq (w i)).symm
    rw [hww]
    linarith [quad_le_opNorm C w]
  have hcs := dotProduct_sq_le v w
  have h1m : 0 < 1 - ‖C‖ := sub_pos.mpr hC
  have hvw_nn : 0 ≤ v ⬝ᵥ w := (mul_nonneg h1m.le (vecNormSq_nonneg w)).trans hlow
  have hsq : (v ⬝ᵥ w) ^ 2 ≤ ((1 - ‖C‖)⁻¹ * vecNormSq v) * (v ⬝ᵥ w) := by
    have hmul := mul_le_mul_of_nonneg_left hlow (mul_nonneg (inv_nonneg.mpr h1m.le) (vecNormSq_nonneg v))
    have hsimp : (1 - ‖C‖)⁻¹ * vecNormSq v * ((1 - ‖C‖) * vecNormSq w) =
        vecNormSq v * vecNormSq w := by field_simp [h1m.ne']
    rw [hsimp] at hmul
    exact hcs.trans (hmul.trans_eq (by ring))
  rcases hvw_nn.eq_or_lt with hz | hp
  · rw [← hz]; exact mul_nonneg (inv_nonneg.mpr h1m.le) (vecNormSq_nonneg v)
  · exact le_of_mul_le_mul_right (by linarith [sq (v ⬝ᵥ w)]) hp

theorem resolvent_mul_le {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) (hC : ‖C‖ < 1)
    {v b : I → ℝ} (h : ∀ i, v i ≤ (C *ᵥ v) i + b i) :
    ∀ i, v i ≤ (resolvent C 1 *ᵥ b) i := by
  intro i
  have hsub (j : I) : ((1 - C) *ᵥ v) j ≤ b j := by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    linarith [h j]
  have hm := resolvent_mul hC
  rw [one_smul] at hm
  have hv : v i = (resolvent C 1 *ᵥ ((1 - C) *ᵥ v)) i := by
    rw [mulVec_mulVec, hm, one_mulVec]
  rw [hv]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hsub j) (resolvent_nonneg hn hC i j)

theorem schur_one_quad {N : Matrix I I ℝ} (hs : N.IsSymm) (hd : ∀ i, N i i = 0)
    {ℓ : ℝ} (hℓp : 0 < ℓ) (hN : ‖N‖ ≤ ℓ) (i : I) :
    let J := {k : I // k ≠ i}
    let C : Matrix J J ℝ := N.submatrix Subtype.val Subtype.val
    let w : J → ℝ := fun k => N i k.val
    ∀ y : J → ℝ, (w ⬝ᵥ y) ^ 2 / ℓ ≤ y ⬝ᵥ ((ℓ • (1 : Matrix J J ℝ) - C) *ᵥ y) := by
  intro J C w y
  let t : ℝ := (w ⬝ᵥ y) / ℓ
  let x : I → ℝ := fun k => if hk : k = i then t else y ⟨k, hk⟩
  have hx_i : x i = t := by simp [x]
  have hx_ne (k : J) : x k.val = y k := by simp [x, k.property]
  have hpsd : 0 ≤ x ⬝ᵥ ((ℓ • (1 : Matrix I I ℝ) - N) *ᵥ x) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hxx : x ⬝ᵥ x = vecNormSq x := by
      unfold dotProduct vecNormSq
      exact Finset.sum_congr rfl fun k _ => (sq (x k)).symm
    rw [hxx]
    have hq := (quad_le_opNorm N x).trans (mul_le_mul_of_nonneg_right hN (vecNormSq_nonneg x))
    linarith
  have hsum_split (f : I → ℝ) : ∑ k : I, f k = f i + ∑ k : J, f k.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
      (fun k => by simp [Finset.mem_erase]) f
  have hxx_split : x ⬝ᵥ x = t ^ 2 + y ⬝ᵥ y := by
    unfold dotProduct
    rw [hsum_split, hx_i, sq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hx_ne]
  have hxNx_split : x ⬝ᵥ (N *ᵥ x) = 2 * t * (w ⬝ᵥ y) + y ⬝ᵥ (C *ᵥ y) := by
    have h1 : x ⬝ᵥ (N *ᵥ x) = ∑ k : I, x k * ∑ j : I, N k j * x j := rfl
    rw [h1, hsum_split]
    have hi_term : x i * ∑ j : I, N i j * x j = t * (w ⬝ᵥ y) := by
      rw [hx_i, hsum_split, hd i, zero_mul, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [hx_ne]
    have hrest : ∑ k : J, x k.val * ∑ j : I, N k.val j * x j =
        t * (w ⬝ᵥ y) + y ⬝ᵥ (C *ᵥ y) := by
      have hterm (k : J) : x k.val * ∑ j : I, N k.val j * x j =
          t * (w k * y k) + y k * ∑ l : J, C k l * y l := by
        rw [hx_ne, hsum_split, hx_i, mul_add]
        congr 1
        · rw [← hs.apply k.val i]; dsimp only [w]; ring
        · congr 1
          exact Finset.sum_congr rfl fun l _ => by rw [hx_ne]; rfl
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [hi_term, hrest]
    ring
  have hexp : x ⬝ᵥ ((ℓ • (1 : Matrix I I ℝ) - N) *ᵥ x) =
      y ⬝ᵥ ((ℓ • (1 : Matrix J J ℝ) - C) *ᵥ y) - (w ⬝ᵥ y) ^ 2 / ℓ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hxx_split, hxNx_split]
    dsimp only [t]
    field_simp [hℓp.ne']
    ring
  linarith

theorem schur_one_resolvent {N : Matrix I I ℝ} (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j)
    (hd : ∀ i, N i i = 0) {ℓ : ℝ} (hℓp : 0 < ℓ) (hN : ‖N‖ ≤ ℓ) (hℓ1 : ℓ < 1) (i : I) :
    let J := {k : I // k ≠ i}
    let C : Matrix J J ℝ := N.submatrix Subtype.val Subtype.val
    let w : J → ℝ := fun k => N i k.val
    w ⬝ᵥ (resolvent C 1 *ᵥ w) ≤ ℓ ^ 2 := by
  intro J C w
  have hCnorm : ‖C‖ ≤ ℓ := (submatrix_norm_le hs hn Subtype.val_injective).trans hN
  have hC_nn : ∀ a b, 0 ≤ C a b := fun a b => hn a.val b.val
  have hstep : ∀ μ : ℝ, ℓ < μ → μ ≤ 1 → w ⬝ᵥ (resolvent C 1 *ᵥ w) ≤ μ ^ 2 := by
    intro μ hℓμ hμ1
    have hμp : 0 < μ := hℓp.trans hℓμ
    have hCμ : ‖C‖ < μ := hCnorm.trans_lt hℓμ
    have hq := schur_one_quad hs hd hμp (hN.trans hℓμ.le) i (resolvent C μ *ᵥ w)
    have hmul : (μ • (1 : Matrix J J ℝ) - C) *ᵥ (resolvent C μ *ᵥ w) = w := by
      rw [mulVec_mulVec, mul_resolvent hCμ, one_mulVec]
    rw [hmul, dotProduct_comm (resolvent C μ *ᵥ w) w] at hq
    have hnn : 0 ≤ w ⬝ᵥ (resolvent C μ *ᵥ w) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hn i a.val)
        (Finset.sum_nonneg fun b _ => mul_nonneg (resolvent_nonneg hC_nn hCμ a b) (hn i b.val))
    have hle_μ : w ⬝ᵥ (resolvent C μ *ᵥ w) ≤ μ := by
      rcases hnn.eq_or_lt with hz | hp
      · rw [← hz]; exact hμp.le
      · rw [div_le_iff₀ hμp, sq] at hq
        exact le_of_mul_le_mul_right (by linarith) hp
    have hmono : w ⬝ᵥ (resolvent C 1 *ᵥ w) ≤ μ * (w ⬝ᵥ (resolvent C μ *ᵥ w)) := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mulVec, dotProduct, mulVec, dotProduct, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hn i a.val)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (resolvent_mono_scale hC_nn hCμ hμ1 a b) (hn i b.val)
    nlinarith
  by_contra hgt
  push Not at hgt
  let δ := min ((1 - ℓ) / 2) ((w ⬝ᵥ (resolvent C 1 *ᵥ w) - ℓ ^ 2) / (3 * (ℓ + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  let μ := ℓ + δ
  have hℓμ : ℓ < μ := by dsimp only [μ]; linarith
  have hμ1 : μ ≤ 1 := by
    have : δ ≤ (1 - ℓ) / 2 := min_le_left _ _
    dsimp only [μ]; linarith
  have hδ2 : δ ≤ (w ⬝ᵥ (resolvent C 1 *ᵥ w) - ℓ ^ 2) / (3 * (ℓ + 1)) := min_le_right _ _
  have hbd := hstep μ hℓμ hμ1
  have hδ1 : δ ≤ 1 := by linarith [min_le_left ((1 - ℓ) / 2) ((w ⬝ᵥ (resolvent C 1 *ᵥ w) - ℓ ^ 2) / (3 * (ℓ + 1)))]
  have hmul : δ * (3 * (ℓ + 1)) ≤ w ⬝ᵥ (resolvent C 1 *ᵥ w) - ℓ ^ 2 :=
    (le_div_iff₀ (by linarith)).mp hδ2
  have hsq : μ ^ 2 = ℓ ^ 2 + 2 * ℓ * δ + δ ^ 2 := by dsimp only [μ]; ring
  nlinarith

theorem schur_two_resolvent {N : Matrix I I ℝ} (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j)
    (hd : ∀ i, N i i = 0) {μ : ℝ} (hμp : 0 < μ) (hN : ‖N‖ ≤ μ) (hμ1 : μ < 1)
    {i j : I} (hij : i ≠ j) :
    let J := {k : I // k ≠ i ∧ k ≠ j}
    let C : Matrix J J ℝ := N.submatrix Subtype.val Subtype.val
    let u : J → ℝ := fun k => N i k.val
    let w : J → ℝ := fun k => N j k.val
    (u + w) ⬝ᵥ (resolvent C 1 *ᵥ (u + w)) ≤ 2 * μ * (μ - N i j) := by
  intro J C u w
  have hCnorm : ‖C‖ ≤ μ := (submatrix_norm_le hs hn Subtype.val_injective).trans hN
  have hC_nn : ∀ a b, 0 ≤ C a b := fun a b => hn a.val b.val
  have huw_nn (k : J) : 0 ≤ (u + w) k := add_nonneg (hn i k.val) (hn j k.val)
  have hstep : ∀ ℓ : ℝ, μ < ℓ → ℓ ≤ 1 →
      (u + w) ⬝ᵥ (resolvent C 1 *ᵥ (u + w)) ≤ 2 * ℓ * (ℓ - N i j) := by
    intro ℓ hμℓ hℓ1
    have hℓp : 0 < ℓ := hμp.trans hμℓ
    have hCℓ : ‖C‖ < ℓ := hCnorm.trans_lt hμℓ
    let y : J → ℝ := resolvent C ℓ *ᵥ (u + w)
    let x : I → ℝ := fun k =>
      if hki : k = i then 1 else if hkj : k = j then 1 else y ⟨k, ⟨hki, hkj⟩⟩
    have hxi : x i = 1 := by simp [x]
    have hxj : x j = 1 := by simp [x, hij.symm]
    have hxk (k : J) : x k.val = y k := by simp [x, k.property.1, k.property.2]
    have hpsd : 0 ≤ x ⬝ᵥ ((ℓ • (1 : Matrix I I ℝ) - N) *ᵥ x) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hxx : x ⬝ᵥ x = vecNormSq x := by
        unfold dotProduct vecNormSq
        exact Finset.sum_congr rfl fun k _ => (sq (x k)).symm
      rw [hxx]
      have hq := (quad_le_opNorm N x).trans
        (mul_le_mul_of_nonneg_right (hN.trans hμℓ.le) (vecNormSq_nonneg x))
      linarith
    have hsplit (f : I → ℝ) : ∑ k : I, f k = f i + f j + ∑ k : J, f k.val := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj_mem, ← add_assoc]
      congr 1
      exact Finset.sum_subtype ((Finset.univ.erase i).erase j)
        (p := fun k => k ≠ i ∧ k ≠ j)
        (fun k => by simp [Finset.mem_erase, and_comm]) f
    have hxx : x ⬝ᵥ x = 2 + y ⬝ᵥ y := by
      unfold dotProduct
      rw [hsplit, hxi, hxj]
      have hs' : ∑ k : J, x k.val * x k.val = ∑ k : J, y k * y k :=
        Finset.sum_congr rfl fun k _ => by rw [hxk]
      rw [hs']; ring
    have hxNx : x ⬝ᵥ (N *ᵥ x) = 2 * N i j + 2 * ((u + w) ⬝ᵥ y) + y ⬝ᵥ (C *ᵥ y) := by
      have h0 : x ⬝ᵥ (N *ᵥ x) = ∑ k : I, x k * ∑ r : I, N k r * x r := rfl
      rw [h0, hsplit]
      have h1 : x i * ∑ r : I, N i r * x r = N i j + u ⬝ᵥ y := by
        rw [hxi, one_mul, hsplit, hd i, hxi, hxj, zero_mul, zero_add, mul_one]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [hxk]
      have h2 : x j * ∑ r : I, N j r * x r = N i j + w ⬝ᵥ y := by
        rw [hxj, one_mul, hsplit, hd j, hxi, hxj, zero_mul, mul_one, add_zero, ← hs.apply j i]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [hxk]
      have h3 : ∑ k : J, x k.val * ∑ r : I, N k.val r * x r =
          (u + w) ⬝ᵥ y + y ⬝ᵥ (C *ᵥ y) := by
        have ht (k : J) : x k.val * ∑ r : I, N k.val r * x r =
            (u k + w k) * y k + y k * ∑ l : J, C k l * y l := by
          rw [hxk, hsplit, hxi, hxj, mul_one, mul_one, mul_add]
          congr 1
          · rw [← hs.apply k.val i, ← hs.apply k.val j]; dsimp only [u, w]; ring
          · congr 1
            exact Finset.sum_congr rfl fun l _ => by rw [hxk]; rfl
        simp_rw [ht, Finset.sum_add_distrib]
        rfl
      rw [h1, h2, h3]
      have hadd : (u + w) ⬝ᵥ y = u ⬝ᵥ y + w ⬝ᵥ y := add_dotProduct u w y
      linarith
    have hmul : (ℓ • (1 : Matrix J J ℝ) - C) *ᵥ y = u + w := by
      dsimp only [y]
      rw [mulVec_mulVec, mul_resolvent hCℓ, one_mulVec]
    have hquad_y : y ⬝ᵥ ((ℓ • (1 : Matrix J J ℝ) - C) *ᵥ y) =
        (u + w) ⬝ᵥ (resolvent C ℓ *ᵥ (u + w)) := by
      rw [hmul, dotProduct_comm]
    have hexp : x ⬝ᵥ ((ℓ • (1 : Matrix I I ℝ) - N) *ᵥ x) =
        2 * (ℓ - N i j) - (u + w) ⬝ᵥ (resolvent C ℓ *ᵥ (u + w)) := by
      have h1 : y ⬝ᵥ ((ℓ • (1 : Matrix J J ℝ) - C) *ᵥ y) = ℓ * (y ⬝ᵥ y) - y ⬝ᵥ (C *ᵥ y) := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hxx, hxNx]
      linarith
    have hle_ℓ : (u + w) ⬝ᵥ (resolvent C ℓ *ᵥ (u + w)) ≤ 2 * (ℓ - N i j) := by linarith
    have hmono : (u + w) ⬝ᵥ (resolvent C 1 *ᵥ (u + w)) ≤
        ℓ * ((u + w) ⬝ᵥ (resolvent C ℓ *ᵥ (u + w))) := by
      rw [dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mulVec, dotProduct, mulVec, dotProduct, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (huw_nn a)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (resolvent_mono_scale hC_nn hCℓ hℓ1 a b) (huw_nn b)
    nlinarith
  by_contra hgt
  push Not at hgt
  let t := N i j
  let err := (u + w) ⬝ᵥ (resolvent C 1 *ᵥ (u + w)) - 2 * μ * (μ - t)
  have ht_nn : 0 ≤ t := hn i j
  let δ := min ((1 - μ) / 2) (err / (4 * (μ + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  let ℓ := μ + δ
  have hμℓ : μ < ℓ := by dsimp only [ℓ]; linarith
  have hℓ1 : ℓ ≤ 1 := by
    have : δ ≤ (1 - μ) / 2 := min_le_left _ _
    dsimp only [ℓ]; linarith
  have hδ1 : δ ≤ 1 := by linarith [min_le_left ((1 - μ) / 2) (err / (4 * (μ + 1)))]
  have hδ2 : δ * (4 * (μ + 1)) ≤ err := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hbd := hstep ℓ hμℓ hℓ1
  have hdiff : 2 * ℓ * (ℓ - t) - 2 * μ * (μ - t) = 2 * δ * (2 * μ + δ - t) := by
    dsimp only [ℓ, t]; ring
  nlinarith

end SpectralNorm

end Low
end Lieb
