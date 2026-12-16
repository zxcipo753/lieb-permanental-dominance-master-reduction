module

public import LiebMasterReductionLean.SpecGate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five
open Real

/-- Directed rational log bounds via four terms of the exponential series. -/
theorem log_two : log 2 ≤ 7 / 10 := by
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (7/10 : ℝ)) 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_threshold : -(81/250 : ℝ) < log (29/40) := by
  rw [lt_log_iff_exp_lt (by norm_num), Real.exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (81/250 : ℝ)) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

def loss (x : ℝ) := x - 1 - 3/10*(x-1)^2 - log x

theorem loss_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt loss ((x-1)*(5-3*x)/(5*x)) x := by
  have h := (hasDerivAt_id' x).sub_const 1
  have h' := (h.sub ((h.pow 2).const_mul (3/10))).sub (Real.hasDerivAt_log hx.ne')
  convert h' using 1
  · rfl
  · norm_num
    field_simp
    ring

theorem loss_monotone {a b : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Set.Icc a b, 0 ≤ (t-1)*(5-3*t)) : MonotoneOn loss (Set.Icc a b) := by
  have hd (t) (ht : t ∈ Set.Icc a b) := loss_deriv (ha.trans_le ht.1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht' := interior_subset ht
  rw [(hd t ht').deriv]
  exact div_nonneg (h t ht') (mul_nonneg (by norm_num) (ha.trans_le ht'.1).le)

theorem loss_antitone {a b : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Set.Icc a b, (t-1)*(5-3*t) ≤ 0) : AntitoneOn loss (Set.Icc a b) := by
  have hd (t) (ht : t ∈ Set.Icc a b) := loss_deriv (ha.trans_le ht.1)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht' := interior_subset ht
  rw [(hd t ht').deriv]
  exact div_nonpos_of_nonpos_of_nonneg (h t ht') (mul_nonneg (by norm_num) (ha.trans_le ht'.1).le)

theorem log_quadratic {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) :
    log x ≤ x-1-3/10*(x-1)^2 := by
  suffices 0 ≤ loss x from sub_nonneg.mp this
  have h1 : 0 ≤ loss 1 := by simp [loss]
  rcases le_total x 1 with h|h
  · have hm : AntitoneOn loss (Set.Icc x 1) :=
      loss_antitone hx (fun t ht => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ht.2) (by linarith [ht.2]))
    exact h1.trans (hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h)
  rcases le_total x (5/3) with ht|ht
  · have hm : MonotoneOn loss (Set.Icc 1 x) :=
      loss_monotone zero_lt_one (fun t ht' => mul_nonneg
        (sub_nonneg.mpr ht'.1) (by linarith [ht'.2]))
    exact h1.trans (hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h)
  have h2 : 0 ≤ loss 2 := by unfold loss; linarith [log_two]
  have hm : AntitoneOn loss (Set.Icc x 2) :=
    loss_antitone hx (fun t ht' => mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (h.trans ht'.1)) (by linarith [ht'.1]))
  exact h2.trans (hm ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu)

theorem log_eigen (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i)
    (ht : ∑ i, x i = 5) (hd : 29 / 40 < ∏ i, x i) :
    ∑ i, (x i - 1)^2 < 27/25 := by
  have hlog := log_threshold.trans (Real.strictMonoOn_log
    (show (29/40 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show ∏ i, x i ∈ Set.Ioi (0:ℝ) from Finset.prod_pos (fun i _ => hx i)) hd)
  rw [Real.log_prod (fun i _ => (hx i).ne')] at hlog
  have hmax (i) : x i ≤ 2 := by
    by_contra! hi
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < x i / 2 by have := hx i; positivity)
    rw [Real.log_div (hx i).ne' (by norm_num)] at h₂
    have hrest (j) : log (x j) ≤ 5/4 * x j - 303/250 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < x j / (4/5) by have := hx j; positivity)
      rw [Real.log_div (hx j).ne' (by norm_num)] at h
      linarith only [h, log_quadratic (x:=4/5) (by norm_num) (by norm_num)]
    have hr := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hrest j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hr
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at ht hlog
    rw [show ((5-1:ℕ):ℝ) = 4 by norm_num] at hr
    linarith only [hr, ht, hlog, hi, h₂, log_two]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => log_quadratic (hx i) (hmax i))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ht, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  norm_num at h
  linarith only [h,hlog]

end Five
end Lieb
