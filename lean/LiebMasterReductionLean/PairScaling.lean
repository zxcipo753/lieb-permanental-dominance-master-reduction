module

public import LiebMasterReductionLean.PairTable

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem pos (h : Data A L) (i : Fin b) : 0 < L i i := zero_lt_one.trans_le (h.lower i)

theorem scale_pos (h : Data A L) (i : Fin b) : 0 < scale L i :=
  Real.rpow_pos_of_pos (pos h i) _

theorem scale_hi (h : Data A L) (i : Fin b) : scale L i ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (h.lower i) (by norm_num)

theorem scale_pow (h : Data A L) (i : Fin b) : scale L i ^ 4 * L i i = 1 := by
  have hp : 0 < L i i := zero_lt_one.trans_le (h.lower i)
  rw [scale,← Real.rpow_mul_natCast hp.le,show (-1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,
    Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']

theorem scale_log (h : Data A L) (i : Fin b) : 4 * Real.log (scale L i) = - Real.log (L i i) := by
  have he := congrArg Real.log (scale_pow h i)
  rw [Real.log_mul (pow_pos (scale_pos h i) 4).ne' (zero_lt_one.trans_le (h.lower i)).ne',
    Real.log_pow,Real.log_one] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith

theorem scale_lo (h : Data A L) (i : Fin b) : 0.59 ≤ scale L i := by
  by_contra! ht
  have he := mul_le_mul (pow_le_pow_left₀ (scale_pos h i).le ht.le 4)
    (h.upper i) (h.nn _ _) (by norm_num)
  linarith only [he,scale_pow h i]

theorem edge_le (h : Data A L) (i j : Fin b) : edges L i j ≤ 1 := by
  rw [edges,of_apply]
  split
  · exact zero_le_one
  next hij =>
    exact (div_le_one (sqrt_pos.mpr (mul_pos (pos h i) (pos h j)))).mpr
      (Real.le_sqrt_of_sq_le (h.cap i j hij))

theorem scale_squared (h : Data A L) (i : Fin b) : scale L i ^ 2 * √(L i i) = 1 := by
  have hp := zero_lt_one.trans_le (h.lower i)
  apply (sq_eq_sq₀ (by positivity : 0 ≤ scale L i^2*√(L i i)) zero_le_one).mp
  rw [mul_pow,sq_sqrt hp.le, ← pow_mul, one_pow]
  exact scale_pow h i

theorem scale_edge (h : Data A L) (i j : Fin b) :
    scale L i * scale L j * √(L i j) = (if i = j then 1 else 0) + √(edges L i j) := by
  by_cases hij : i = j
  · subst j
    rw [edges_diag,ite_eq_left rfl,sqrt_zero,add_zero,← sq,scale_squared h]
  rw [ite_eq_right hij,zero_add]
  apply (sq_eq_sq₀ (mul_nonneg (mul_pos (scale_pos h i) (scale_pos h j)).le
    (sqrt_nonneg _)) (sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (edges_nn h.nn i j),mul_pow,mul_pow,Real.sq_sqrt (h.nn i j),
    edges,of_apply,ite_eq_right hij,Real.sqrt_mul (h.nn i i)]
  have hp (k) := Real.sqrt_pos.mpr (pos h k)
  rw [eq_div_iff (mul_pos (hp i) (hp j)).ne']
  linear_combination L i j * (congrArg₂ (· * ·) (scale_squared h i) (scale_squared h j))

theorem scaled_perm (h : Data A L) :
    L.permanent = (∏ i, L i i) * (1 + edges L).permanent := by
  let f i := √(L i i)
  have hp (i) := zero_lt_one.trans_le (h.lower i)
  have hf (i) : 0 < f i := sqrt_pos.mpr (hp i)
  have he (i j) : L i j = f i * (1+edges L) i j * f j := by
    rw [Matrix.add_apply]
    by_cases hij : i = j
    · subst j
      rw [one_apply_eq,edges_diag, add_zero,mul_one,← sq]
      exact (Real.sq_sqrt (hp i).le).symm
    rw [one_apply_ne hij,zero_add,edges,of_apply,ite_eq_right hij,Real.sqrt_mul (hp i).le]
    change _ = f i * (_/(f i*f j)) * f j
    have := hf i
    have := hf j
    field_simp
  rw [Lieb.scaled_perm f f he,← sq,← Finset.prod_pow]
  have hx (i) : f i ^ 2 = L i i := Real.sq_sqrt (hp i).le
  simp_rw [hx]

theorem price_product (h : Data A L) :
    L.permanent ≤ (∏ i, L i i) * ∏ i, √(1+radius (edges L) i^2) := by
  have hm (i j) : 0 ≤ (1+edges L) i j := by
    rw [Matrix.add_apply,Matrix.one_apply]
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (edges_nn h.nn _ _)
  have hd (i) : (1+edges L) i i = 1 := by simp [edges_diag]
  have ht (i) : Reveal.moving (1+edges L) i = radius (edges L) i := by
    rw [Reveal.moving,radius,← Finset.add_sum_erase _ _ (Finset.mem_univ i),edges_diag,zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Matrix.add_apply,one_apply_ne (Finset.mem_erase.mp hj).1.symm,zero_add]
  rw [scaled_perm h]
  have hh := Reveal.product_bound hm
  simp only [hd,one_pow,ht] at hh
  exact mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg fun i _ => h.nn i i)

end Discount
end Lieb
