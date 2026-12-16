module

public import LiebMasterReductionLean.AffineLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {a : I → ℝ}

theorem shortfall [DecidableEq I] (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i < 1) :
    (∑ i, (a i - log (1+a i))) - baseLog a ≤
      (1-∑ i, a i)⁻¹ * (mass a - 1 - energy a) := by
  have hu (i) : a i < 1 :=
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans_lt ht
  have h₁ := (Q_mean a).push (Q_cont a) ha
  have h₂ := (residual_mean ha hu).mul (1-∑ i, a i)⁻¹
  have h₃ := ((Mean.const 1).sub h₁).add h₂
  have he := ((density_log a).sub (base_mean ha ht)).le h₃ fun z =>
    log_estimate (positive a z) (sub_pos.mpr ht) (Q_lower ha _)
  rwa [sub_self,zero_add] at he

omit [Fintype I] in
theorem product_lower (h : ∀ i, a i ^ 2 ≤ 1) (s : Finset I) :
    1 - ∑ i ∈ s, a i ^ 2 ≤ ∏ i ∈ s, (1-a i^2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h i)))
    linarith only [mul_nonneg (sq_nonneg (a i))
      (Finset.sum_nonneg (s:=s) fun j _ => sq_nonneg (a j))]

theorem mass_error (h : energy a < 1) :
    mass a - 1 - energy a ≤ energy a ^ 2 / (1 - energy a) := by
  have he (i) : a i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)).trans h.le
  have hm : mass a ≤ 1/(1 - energy a) := by
    rw [mass,← one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr h) (product_lower he _)
  refine (sub_le_sub (sub_le_sub hm le_rfl) le_rfl).trans_eq ?_
  have hh := sub_pos.mpr h
  field_simp
  ring

theorem scalar_bound {s e r : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1) (he : 0 ≤ e)
    (hn : e ≤ s^2) (hr : r ≤ 1.415*s) :
    (1-r)⁻¹ * (e^2 / (1-e)) ≤ 1.18*s^4 := by
  have hm : e ≤ 0.01 := by nlinarith
  have hp : 0.8585 ≤ 1-r := by linarith
  have hq : 0.99 ≤ 1-e := by linarith
  rw [inv_mul_eq_div,div_le_iff₀ (by linarith),div_le_iff₀ (by linarith)]
  have hu := mul_le_mul hp hq (by norm_num) (by linarith)
  linarith only [pow_le_pow_left₀ he hn 2,mul_le_mul_of_nonneg_left hu (pow_nonneg hs 4),
    pow_nonneg hs 4]

end Affine
end Lieb
