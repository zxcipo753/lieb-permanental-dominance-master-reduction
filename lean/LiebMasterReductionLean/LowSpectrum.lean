module

public import LiebMasterReductionLean.LowStep

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d : ℕ}

def capVec (P : Trial d) (r : ℝ) (k : Fin d) : ℝ := min (P.t k) r

def capTrial (P : Trial d) {r : ℝ} (hr : 0 ≤ r) : Trial d where
  U := P.U
  t := capVec P r
  nn k := le_min (P.nn k) hr

def capMat (P : Trial d) (r : ℝ) : Square d := P.mat (capVec P r)

theorem capMat_zero (P : Trial d) : capMat P 0 = 0 := by
  have he : capVec P 0 = 0 := by
    funext k
    exact min_eq_right (P.nn k)
  rw [capMat, he, Trial.mat, diagReal]
  simp

theorem few_cap_nonneg (P : Trial d) (hf : few P.t) {r : ℝ} (hr : 0 ≤ r) :
    few (capVec P r) := by
  unfold few at hf ⊢
  refine (Finset.card_le_card fun k hk => ?_).trans hf
  rw [Finset.mem_filter] at hk ⊢
  refine ⟨Finset.mem_univ _, fun h0 => hk.2 ?_⟩
  rw [capVec, h0, min_eq_left hr]

theorem capped_capMat (P : Trial d) (hf : few P.t) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    Capped (capMat P r) := by
  have h := capped_trial (capTrial P hr0) (few_cap_nonneg P hf hr0)
    (fun k => (min_le_right _ _).trans hr1)
  exact h

theorem capMat_sub_psd (P : Trial d) {p q : ℝ} (hpq : p ≤ q) :
    (capMat P q - capMat P p).PosSemidef := by
  rw [capMat, capMat, mat_sub]
  exact mat_psd P fun k => sub_nonneg.mpr (min_le_min_left (P.t k) hpq)

theorem full_sub_capMat_psd (P : Trial d) (r : ℝ) :
    (P.T - capMat P r).PosSemidef := by
  rw [Trial.T, capMat, mat_sub]
  exact mat_psd P fun k => sub_nonneg.mpr (min_le_left (P.t k) r)

theorem adjusted_mat (P : Trial d) (u : Fin d → ℝ) :
    adjusted (P.mat u) = P.mat (fun k => u k * (0.94 - u k)) := by
  rw [adjusted, product_mat]
  have hsmul : ((0.94 : ℝ) : ℂ) • P.mat u = P.mat (fun k => 0.94 * u k) := by
    rw [Trial.mat, Trial.mat, diagReal, diagReal, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsmul, mat_sub]
  congr 1
  funext k
  ring

def overlap (P Q : Trial d) (k l : Fin d) : ℝ := ‖(P.U.valᴴ * Q.U.val) k l‖ ^ 2

theorem overlap_nn (P Q : Trial d) (k l : Fin d) : 0 ≤ overlap P Q k l := sq_nonneg _

theorem overlap_symm (P Q : Trial d) (k l : Fin d) : overlap P Q k l = overlap Q P l k := by
  unfold overlap
  have h : (P.U.valᴴ * Q.U.val) k l = star ((Q.U.valᴴ * P.U.val) l k) := by
    have he : (Q.U.valᴴ * P.U.val)ᴴ = P.U.valᴴ * Q.U.val := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← he, conjTranspose_apply]
  rw [h, norm_star]

theorem overlap_row_sum (P Q : Trial d) (k : Fin d) : ∑ l, overlap P Q k l = 1 := by
  let W := P.U.valᴴ * Q.U.val
  have hW : W * Wᴴ = 1 := by
    simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.U.val Q.U.valᴴ, show Q.U.val * Q.U.valᴴ = 1 from Q.U.property.2,
      Matrix.one_mul, show P.U.valᴴ * P.U.val = 1 from P.U.property.1]
  have hk := congrArg (fun M : Square d => (M k k).re) hW
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq, Complex.one_re,
    Complex.re_sum] at hk
  rw [← hk]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [overlap, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem overlap_col_sum (P Q : Trial d) (l : Fin d) : ∑ k, overlap P Q k l = 1 := by
  simp_rw [overlap_symm P Q]
  exact overlap_row_sum Q P l

theorem trace_mat_mul (P Q : Trial d) (u v : Fin d → ℝ) :
    (P.mat u * Q.mat v).trace.re = ∑ k, ∑ l, overlap P Q k l * u k * v l := by
  let W := P.U.valᴴ * Q.U.val
  have htr : (P.mat u * Q.mat v).trace = (diagReal u * W * diagReal v * Wᴴ).trace := by
    simp only [Trial.mat, W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm P.U.val]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [diagReal, diagReal, mul_diagonal, diagonal_mul, conjTranspose_apply]
  have he : (u k : ℂ) * W k l * (v l : ℂ) * star (W k l) =
      ((overlap P Q k l * u k * v l : ℝ) : ℂ) := by
    rw [overlap, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_mul,
      ← Complex.mul_conj, ← Complex.star_def]
    change (u k : ℂ) * W k l * (v l : ℂ) * star (W k l) =
      (W k l * star (W k l)) * (u k : ℂ) * (v l : ℂ)
    ring
  rw [he, Complex.ofReal_re]

theorem density_trace_eq {n : ℕ} (X : ArrayM d n) :
    (Marginal.density X).trace = (↑(n + 1 : ℕ) : ℂ) * (Xᴴ * X).permanent := by
  have h := Marginal.marked_trace X (fun _ => (1 : ℝ))
  have hdiag : diagReal (fun _ : Fin d => (1 : ℝ)) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [diagReal, Matrix.one_apply, hij]
  rw [hdiag, Matrix.one_mul] at h
  rw [← h]
  simp only [moment, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  have hm := Marginal.diagonal_moment X (fun _ => (1 : ℝ))
  rw [hdiag, Matrix.mul_one] at hm
  simp only [moment, Finset.prod_const_one, Complex.ofReal_one, one_mul] at hm
  rw [hm]
  simp

theorem trial_of_density (X : ArrayM d 3) (hp : 0 < (Xᴴ * X).permanent.re) :
    ∃ P : Trial d,
      P.T = (((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ) • Marginal.density X ∧
      few P.t ∧ ∑ k, P.t k = 4 := by
  let D : Square d := (((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ) • Marginal.density X
  have hD : D.PosSemidef := (density_psd X).smul (cast_mono (inv_nonneg.mpr hp.le))
  obtain ⟨P, hP⟩ := Trial.of_psd hD
  have hdiag : diagReal P.t = P.U.valᴴ * D * P.U.val := by
    rw [← hP, Trial.T, Trial.mat]
    simp only [Matrix.mul_assoc]
    rw [show P.U.valᴴ * P.U.val = 1 from P.U.property.1, Matrix.mul_one,
      ← Matrix.mul_assoc P.U.valᴴ P.U.val, show P.U.valᴴ * P.U.val = 1 from P.U.property.1,
      Matrix.one_mul]
  have hrank : (diagReal P.t).rank ≤ 4 := by
    rw [hdiag]
    have h1 : (P.U.valᴴ * D * P.U.val).rank ≤ D.rank :=
      (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have h2 : D.rank ≤ (Marginal.density X).rank := by
      have hsc : D = diagonal (fun _ => (((Xᴴ * X).permanent.re⁻¹ : ℝ) : ℂ)) *
          Marginal.density X := by
        ext i j; simp [D, diagonal_mul]
      rw [hsc]
      exact rank_mul_le_right _ _
    exact h1.trans (h2.trans (density_rank X))
  have hfew : few P.t := by
    unfold few
    rw [diagReal, rank_diagonal, Fintype.card_subtype] at hrank
    have heq : (Finset.univ.filter fun k => P.t k ≠ 0) =
        (Finset.univ.filter fun k => ((P.t k : ℂ) ≠ 0)) := by
      ext k; simp
    rwa [heq]
  have hsum : ∑ k, P.t k = 4 := by
    rw [← real_trace P, hP]
    simp only [D, trace_smul, smul_eq_mul, density_trace_eq X, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have him : (Xᴴ * X).permanent.im = 0 :=
      (Complex.nonneg_iff.mp (permanent_nonneg (posSemidef_conjTranspose_mul_self X))).2.symm
    have h4 : (↑(3 + 1 : ℕ) : ℂ) = (4 : ℂ) := by norm_num
    rw [h4]
    simp only [Complex.re_ofNat, Complex.im_ofNat, him, mul_zero, sub_zero]
    field_simp [hp.ne']
  exact ⟨P, hP, hfew, hsum⟩

end Low
end Lieb
