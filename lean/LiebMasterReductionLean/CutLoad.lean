module

public import LiebMasterReductionLean.LogTangent

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Nested

variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

def scale (L : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) := L i i ^ (-1/4 : ℝ)

structure Shape (A : Pack 4 b) (L : Matrix (Fin b) (Fin b) ℝ) : Prop where
  lower : ∀ i, 1 ≤ L i i
  lo : ∀ i, 0.7825 ≤ scale L i
  hi : ∀ i, scale L i ≤ 1
  diag : ∀ i, threshold (scale L i) ≤ scale L i ^ 2 * quarticB A i
  row : ∀ i j, i ≠ j → L i j ≤ ∏ r, Real.sqrt (rowEnergy (block A i j) r)

theorem scale_pos (h : Shape A L) (i : Fin b) : 0 < scale L i :=
  lt_of_lt_of_le (by norm_num) (h.lo i)

theorem scale_pow (h : Shape A L) (i : Fin b) : scale L i ^ 4 * L i i = 1 := by
  have hp : 0 < L i i := zero_lt_one.trans_le (h.lower i)
  rw [scale,← Real.rpow_mul_natCast hp.le,show (-1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,
    Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']

theorem scale_log (h : Shape A L) (i : Fin b) : 4 * Real.log (scale L i) = - Real.log (L i i) := by
  have he := congrArg Real.log (scale_pow h i)
  rw [Real.log_mul (pow_pos (scale_pos h i) 4).ne' (zero_lt_one.trans_le (h.lower i)).ne',
    Real.log_pow,Real.log_one] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith

theorem threshold_sum (h : Shape A L) (i : Fin b) :
    2 ≤ scale L i + threshold (scale L i) := by
  rw [threshold,← min_add_add_left,le_min_iff]
  constructor <;> linarith only [h.lo i,h.hi i]

def load (L : Matrix (Fin b) (Fin b) ℝ) (i j : Fin b) :=
  if i = j then threshold (scale L i)
  else scale L i * scale L j * Real.sqrt (L i j)

theorem load_nonneg (h : Shape A L) (i j : Fin b) : 0 ≤ load L i j := by
  unfold load
  split
  · linarith only [threshold_sum h i,h.hi i]
  exact mul_nonneg (mul_pos (scale_pos h i) (scale_pos h j)).le (Real.sqrt_nonneg _)

theorem load_power (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j) (i j : Fin b) :
    load L i j ^ 4 ≤ (scale L i * scale L j)^4 * ∏ k, rowEnergy (block A i j) k := by
  by_cases he : i = j
  · subst j
    have hl : load L i i ≤ scale L i ^ 2 * quarticB A i := by
      rw [load,ite_eq_left rfl]; exact h.diag i
    refine (pow_le_pow_left₀ (load_nonneg h i i) hl 4).trans_eq ?_
    rw [mul_pow,quarticB,← Real.rpow_mul_natCast (Finset.prod_nonneg fun _ _ => energy_nonneg _ _),
      show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one,← sq]
  rw [load,ite_eq_right he,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  conv_lhs => rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (hn i j)]
  have hr := pow_le_pow_left₀ (hn i j) (h.row i j he) 2
  rw [← Finset.prod_pow] at hr
  exact hr.trans_eq (Finset.prod_congr rfl fun _ _ => Real.sq_sqrt (energy_nonneg _ _))


def var (A : Pack 4 b) (u : Fin b → ℝ) (i : Fin b) (k : Fin 4) :=
  covarianceIncrement A (fun z => u z.1) (i,k)

theorem var_eq (A : Pack 4 b) (u : Fin b → ℝ) (i : Fin b) (k : Fin 4) :
    var A u i k = ∑ j, rowEnergy (block A i j) k * u j := by
  rw [var,covarianceIncrement,Fintype.sum_prod_type]
  simp only [rowEnergy,Finset.sum_mul]
  rfl

theorem var_pos (hu : ∀ i, A i i = 1) (h : Shape A L) (i : Fin b) (k : Fin 4) :
    0 < var A (scale L) i k := by
  rw [var_eq]
  refine (mul_pos (zero_lt_one.trans_le (Five.unit_energy hu i k)) (scale_pos h i)).trans_le ?_
  exact Finset.single_le_sum (f := fun j => rowEnergy (block A i j) k * scale L j)
    (fun j _ => mul_nonneg (energy_nonneg _ _) (scale_pos h j).le) (Finset.mem_univ i)

/-- The geometric mean estimate preceding (a13) for arbitrary nonnegative
coefficients. Scaling by xᵢ avoids division at every edge. -/
theorem variances (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j)
    {c : Fin b → ℝ} (hc : ∀ i, 0 ≤ c i) (i : Fin b) :
    (scale L i + ∑ j, load L i j * c j)^4 ≤
      ∏ k, (scale L i * (1 + var A (fun j => scale L j * c j) i k)) := by
  let f (j : Fin b) (k : Fin 4) := rowEnergy (block A i j) k * (scale L j * c j)
  let z (j : Fin b) := load L i j * c j / scale L i
  have hx := scale_pos h i
  have hh (j) : z j ^ 4 ≤ ∏ k, f j k := by
    have he := load_power h hn i j
    rw [mul_pow] at he
    unfold z f
    rw [div_pow,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,mul_pow,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right he (pow_nonneg (hc j) 4)).trans_eq (by ring)
  have hg := Balance.sum_geometric (Fin b) f z (fun j _ =>
    mul_nonneg (energy_nonneg _ _) (mul_nonneg (scale_pos h j).le (hc j)))
    (fun j => div_nonneg (mul_nonneg (load_nonneg h i j) (hc j)) hx.le) hh
  simp_rw [var_eq]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have he : scale L i + ∑ j, load L i j * c j = scale L i * (1+∑ j, z j) := by
    unfold z
    rw [← Finset.sum_div, mul_add,mul_one,mul_div_cancel₀ _ hx.ne']
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left hg (pow_nonneg hx.le _)

end Nested
end Lieb
