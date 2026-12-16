module

public import LiebMasterReductionLean.DensityBasis

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Marginal
open Tilt
variable {n d : ℕ} {a : Fin d → ℝ} {ε : ℝ}

theorem inverse_rank (ha : ∀ i, 0 ≤ a i) (he : 0 < ε) :
    (diagReal (fun i => (a i + ε)⁻¹) * diagReal a).trace.re ≤ (diagReal a).rank := by
  simp only [diagReal, diagonal_mul_diagonal,trace_diagonal,Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im, zero_mul,sub_zero,rank_diagonal,Fintype.card_subtype]
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : a i = 0
  · simp [h]
  rw [ite_eq_left (by simpa using h),inv_mul_eq_div]
  exact (div_le_one (add_pos_of_nonneg_of_pos (ha i) he)).mpr (by linarith)

def trial (n : ℕ) (a : Fin d → ℝ) (ε : ℝ) (i : Fin d) :=
  ((a i + ε) ^ (↑(n+1 : ℕ) : ℝ)⁻¹)⁻¹

theorem trial_pos (ha : ∀ i, 0 ≤ a i) (he : 0 < ε) (n : ℕ) (i : Fin d) :
    0 < trial n a ε i :=
  inv_pos.mpr (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (ha i) he) _)

theorem trial_left (X : ArrayM d n) (hd : density X = diagReal a)
    (ha : ∀ i, 0 ≤ a i) (he : 0 < ε) :
    (Xᴴ * diagReal (trial n a ε) * X).permanent.re ≤ 1 := by
  have hp := single_slot X (fun i => (trial_pos ha he n i).le)
  have hc (i : Fin d) : (trial n a ε i)^(n+1) = (a i + ε)⁻¹ := by
    rw [trial, inv_pow, Real.rpow_inv_natCast_pow (add_nonneg (ha i) he.le) (by omega)]
  simp only [hc,hd] at hp
  have hr := density_rank X
  rw [hd] at hr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(n+1 : ℕ) : ℝ))
  rw [mul_one]
  exact hp.trans ((inverse_rank ha he).trans (Nat.cast_le.mpr hr))

theorem trial_right (Y : ArrayM d n) (ha : ∀ i, 0 ≤ a i) (he : 0 < ε) :
    (↑(n+1 : ℕ) : ℝ) * (Yᴴ * diagReal (fun i => (trial n a ε i)⁻¹) * Y).permanent.re ≤
      (diagReal a * density Y).trace.re + ε * (density Y).trace.re := by
  have hp := single_slot Y (fun i => (inv_pos.mpr (trial_pos ha he n i)).le)
  have hc (i : Fin d) : ((trial n a ε i)⁻¹)^(n+1) = a i + ε := by
    rw [trial, inv_inv, Real.rpow_inv_natCast_pow (add_nonneg (ha i) he.le) (by omega)]
  simp only [hc] at hp
  refine hp.trans_eq ?_
  simp only [diagReal,Matrix.trace,diag_apply,diagonal_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _

end Marginal
end Lieb
