module

public import LiebMasterReductionLean.DenseScalar
public import LiebMasterReductionLean.TripleCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Nested
open Panels Real

variable {A : Pack 4 3} {q x : Fin 3 → ℝ}

def factor (i j : Fin 3) := if i = j then (1:ℝ) else 0.705

theorem factor_nonneg (i j) : 0 ≤ factor i j := by unfold factor; split <;> norm_num

theorem factor_sum (i : Fin 3) : ∑ j, factor i j = 2.41 := by
  fin_cases i <;> norm_num [factor,Fin.sum_univ_three]

theorem product_signal (hx : ∀ i, 0 < x i) (hq : ∀ i, x i ^ 4 * q i = 1)
    (he : ∀ i j, factor i j ^ 4 * (q i*q j) ≤ ∏ k, rowEnergy (block A i j) k)
    (i : Fin 3) :
    (x i+2.41)^4 ≤ ∏ k, (x i*(1 + var A x i k)) := by
  let f (j : Fin 3) (k : Fin 4) := rowEnergy (block A i j) k * x j
  let z (j : Fin 3) := factor i j / x i
  have hh (j) : z j ^ 4 ≤ ∏ k, f j k := by
    unfold z f
    rw [div_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,div_le_iff₀ (pow_pos (hx _) _)]
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he i j)
      (pow_nonneg (hx j).le 4)) (pow_nonneg (hx i).le 4)
    refine le_trans (le_of_eq ?_) ht
    linear_combination - factor i j ^4 * (congrArg₂ (· * ·) (hq i) (hq j))
  have hg := Balance.sum_geometric (Fin 3) f z (fun j _ =>
    mul_nonneg (energy_nonneg _ _) (hx j).le)
    (fun j => div_nonneg (factor_nonneg i j) (hx i).le) hh
  simp_rw [var_eq]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have ht : x i + 2.41 = x i * (1+∑ j, z j) := by
    unfold z
    rw [← Finset.sum_div, factor_sum, mul_add,mul_one,mul_div_cancel₀ _ (hx i).ne']
  rw [ht,mul_pow]
  exact mul_le_mul_of_nonneg_left hg (pow_nonneg (hx i).le _)

theorem product_gain (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (hq : ∀ i, 1 ≤ q i)
    (he : ∀ i j, factor i j ^ 4 * (q i*q j) ≤ ∏ k, rowEnergy (block A i j) k) :
    6 * ∏ i, q i ≤ A.permanent.re := by
  let x i := q i ^ (-1/4:ℝ)
  have ht (i) := zero_lt_one.trans_le (hq i)
  have hx (i) : 0 < x i := Real.rpow_pos_of_pos (ht i) _
  have hr (i) : x i^4*q i = 1 := by
    unfold x
    rw [← Real.rpow_mul_natCast (ht i).le,show (-1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,
      Real.rpow_neg_one,inv_mul_cancel₀ (ht i).ne']
  have hi (i) : x i ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hq i) (by norm_num)
  have hh := covariance_of_tilt gaussian_tilt _ A hp hu (fun r => x r.1) (fun r => (hx r.1).le)
  rw [Fintype.sum_prod_type] at hh
  have hv (i k) : 0 < var A x i k := by
    rw [var_eq]
    refine (mul_pos (zero_lt_one.trans_le (Five.unit_energy hu i k)) (hx i)).trans_le ?_
    exact Finset.single_le_sum (f := fun j => rowEnergy (block A i j) k * x j)
      (fun j _ => mul_nonneg (energy_nonneg _ _) (hx j).le) (Finset.mem_univ i)
  have hf (i : Fin 3) : 0.6 + log (q i) ≤ ∑ k, (phi (var A x i k) - x i * J (var A x i k)) := by
    have hs := dense_variance (hx i) (hi i) (hv i) (product_signal hx hr he i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    norm_num only [Nat.cast_ofNat] at hs
    unfold x at hs ⊢
    rw [Real.log_rpow (ht i)] at hs
    linarith only [hs]
  have hz := Finset.prod_pos (s:=Finset.univ) fun i _ => ht i
  apply (Real.log_le_log_iff (mul_pos (by norm_num) hz) (Balance.unit_positive hp hu)).mp
  rw [Real.log_mul (by norm_num) hz.ne',Real.log_prod (fun i _ => (ht i).ne')]
  have hm := (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hf i).trans hh
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  norm_num only [Nat.cast_ofNat] at hm
  linarith only [hm,log_six]

end Nested
end Lieb
