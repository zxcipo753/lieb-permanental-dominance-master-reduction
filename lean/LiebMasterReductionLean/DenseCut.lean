module

public import LiebMasterReductionLean.CutLoad

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Nested
open Real Panels
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem signal_gain (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) (h : Shape A L)
    (hn : ∀ i j, 0 ≤ L i j) (hs : ∀ i, 3.41 ≤ scale L i + ∑ j, load L i j) :
    (b : ℝ) * 0.6 + log (∏ i, L i i) ≤ log A.permanent.re := by
  have hh := covariance_of_tilt gaussian_tilt _ A hp hu (fun r => scale L r.1)
    (fun r => (scale_pos h r.1).le)
  rw [Fintype.sum_prod_type] at hh
  have he (i : Fin b) : 0.6 + log (L i i) ≤ ∑ k, (phi (var A (scale L) i k) -
      scale L i * J (var A (scale L) i k)) := by
    have hv := variances h hn (c := fun _ => 1) (fun _ => zero_le_one) i
    simp only [mul_one] at hv
    have ht := signal (scale_pos h i) (h.hi i) (var_pos hu h i)
      ((pow_le_pow_left₀ (by norm_num) (hs i) 4).trans hv)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    norm_num only [Nat.cast_ofNat] at ht
    rw [scale_log h i] at ht
    linarith only [ht]
  rw [Real.log_prod (fun i _ => (zero_lt_one.trans_le (h.lower i)).ne')]
  have hm := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  exact hm.trans hh

theorem factorial_bound (hn : ∀ i j, 0 ≤ L i j)
    (he : ∀ i j, i ≠ j → L i j ≤ Real.sqrt (L i i * L j j)) :
    L.permanent ≤ b.factorial * ∏ i, L i i := by
  let f i := Real.sqrt (L i i)
  have h (i j) : L i j ≤ f i * f j := by
    by_cases hij : i = j
    · subst j; rw [← sq]; exact (Real.sq_sqrt (hn i i)).ge
    simpa [f, Real.sqrt_mul (hn i i)] using he i j hij
  have ht (σ : Perm (Fin b)) : (∏ i, L (σ i) i) ≤ ∏ i, L i i := by
    refine (Finset.prod_le_prod₀ (fun i _ => hn (σ i) i) (fun i _ => h (σ i) i)).trans_eq ?_
    rw [Finset.prod_mul_distrib,Equiv.prod_comp σ f,← sq,← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hn _ _)
  refine (Finset.sum_le_sum fun σ _ => ht σ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem edge_signal (h : Shape A L) (hd : ∀ i, L i i ≤ packetP A i)
    {i j : Fin b} (hij : i ≠ j)
    (hw : Real.sqrt (packetP A i * packetP A j)/2 ≤ L i j) :
    0.705 ≤ load L i j := by
  have hi := zero_lt_one.trans_le (h.lower i)
  have hj := zero_lt_one.trans_le (h.lower j)
  have hx := scale_pos h i
  have hy := scale_pos h j
  have hl : Real.sqrt (L i i * L j j)/2 ≤ L i j := by
    refine le_trans ?_ hw
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul (hd i) (hd j)
      hj.le (hi.le.trans (hd i)))) (by norm_num)
  have hn := (by positivity : 0 ≤ Real.sqrt (L i i * L j j)/2).trans hl
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (load_nonneg h i j)
  rw [load,ite_eq_right hij, mul_pow,mul_pow,
    show Real.sqrt (L i j) ^ 4 = L i j ^ 2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hn]]
  have he := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow,Real.sq_sqrt (mul_pos hi hj).le] at he
  have ht := congrArg₂ (· * ·) (scale_pow h i) (scale_pow h j)
  linarith only [ht,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ scale L i ^ 4 * scale L j ^ 4)]

end Nested
end Lieb
