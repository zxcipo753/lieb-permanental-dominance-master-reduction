module

public import LiebMasterReductionLean.EqualRows

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Rows

variable {n : ℕ} {A : Table n}

theorem amgm {n : ℕ} [NeZero n] (v : Vec n) (hv : ∀ k, 0 ≤ v k) :
    (∏ k, v k) * (n : ℝ)^n ≤ (∑ k, v k)^n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) v
    (fun _ _ => by norm_num) (by simpa using hp) (fun k _ => hv k)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at he
  have hn := Finset.prod_nonneg (s := Finset.univ) fun k _ => hv k
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg hn _) he n
  rwa [Real.rpow_inv_natCast_pow hn (NeZero.ne n), div_pow, le_div_iff₀ (pow_pos hp _)] at ht

theorem best_bound [NeZero n] (ha : Best A) :
    per A ^ 2 * (n : ℝ)^n ≤ (n.factorial : ℝ)^2 := by
  have he : per A = (n.factorial : ℝ) * ∏ k, A 0 k := by
    rw [per,permanent]
    have h (g : Perm (Fin n)) : ∏ i, Matrix.of A (g i) i = ∏ k, A 0 k := by
      exact Finset.prod_congr rfl fun k _ => congrFun (best_rows ha (g k) 0) k
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hx := amgm (fun k => A 0 k ^ 2) (fun _ => sq_nonneg _)
  have hn := (ha.goodRows 0).2
  unfold energy at hn
  rw [hn,one_pow,Finset.prod_pow] at hx
  rw [he,mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (sq_nonneg _) hx

theorem row_product (A : Table n) (hn : ∀ i, 0 ≤ A i) :
    0 ≤ per A := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => hn _ j

theorem table_bound [NeZero n] (A : Table n) (hn : ∀ i, 0 ≤ A i) :
    per A ^ 2 * (n : ℝ)^n ≤ (n.factorial : ℝ)^2 * ∏ i, energy (A i) := by
  by_cases hp : ∀ i, 0 < energy (A i)
  · let C : Table n := fun i => unit (A i)
    have hc : admissible C := fun i => unit_good (hp i)
    obtain ⟨B,hb⟩ := best_exists n
    have hv := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (row_product C (fun i => (hc i).1)) (hb.maximum C hc) 2)
      (by positivity : 0 ≤ (n : ℝ)^n)).trans (best_bound hb)
    have he : per A = (∏ i, Real.sqrt (energy (A i))) * per C := by
      rw [per,per,perm_rows,perm_rows,Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      change A i (g i) = Real.sqrt (energy (A i)) * (|A i (g i)| / Real.sqrt (energy (A i)))
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne', abs_of_nonneg (hn i _)]
    rw [he, mul_pow, ← Real.sqrt_prod _ (fun i _ => (hp i).le),
      Real.sq_sqrt (Finset.prod_nonneg fun i _ => (hp i).le),mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right hv (Finset.prod_nonneg fun i _ => (hp i).le)
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  have hz := hi.antisymm (energy_nonneg _)
  have he : per A = 0 := by
    rw [per,perm_rows]
    refine Finset.sum_eq_zero fun g _ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact congrFun (energy_zero hz) (g i)
  rw [he,zero_pow (by decide),zero_mul,Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]

end Rows

/-- Squared form of the sharp Hadamard-type permanent inequality.
This argument uses no assumptions on the phases or rank. -/
theorem permanent_rows {n : ℕ} [NeZero n] (C : Square n) :
    ‖C.permanent‖ ^ 2 * (n : ℝ)^n ≤ (n.factorial : ℝ)^2 * ∏ i, rowEnergy C i := by
  have h := Rows.table_bound (fun i j => ‖C i j‖) (fun _ _ => norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_perm_le C) 2)
    (by positivity : 0 ≤ (n : ℝ)^n)).trans h

theorem determinant_rows {n : ℕ} (C : Square n) :
    ‖C.det‖^2 ≤ ∏ i, rowEnergy C i := by
  have h := (diagonal_sandwich (posSemidef_self_mul_conjTranspose C)).1
  rw [det_mul,det_conjTranspose,← norm_sq_complex] at h
  have he (i) : (C * Cᴴ) i i = (rowEnergy C i : ℂ) := by
    rw [Matrix.mul_apply,rowEnergy,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (norm_sq_complex (C i j)).symm
  simp_rw [he,← Complex.ofReal_prod] at h
  exact Complex.re_le_re h

end Lieb
