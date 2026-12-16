module

public import LiebMasterReductionLean.Replace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

theorem radial_moment (n : ℕ) :
    Integrable (fun z : ℂ => (‖z‖^2)^n * weight z) ∧
      (∫ z : ℂ, (‖z‖^2)^n * weight z) = n.factorial := by
  have hp : (0:ℝ) < n+1 := by positivity
  have hi := Real.GammaIntegral_convergent hp
  have he := Real.Gamma_eq_integral hp
  simp only [add_sub_cancel_right,rpow_natCast,Gamma_nat_eq_factorial,
    mul_comm (exp _)] at hi he
  have h := radial_law (g := fun t => t^n) (by fun_prop) hi
  exact ⟨h.1,h.2.trans he.symm⟩

theorem projection_moment {v : I → ℂ} (hv : square v = 1) (n : ℕ) :
    Integrable (fun z => (‖proj v z‖^2)^n * gaussian z) ∧
      (∫ z, (‖proj v z‖^2)^n * gaussian z) = n.factorial := by
  have h := projection_law (g := fun w => (‖w‖^2)^n) hv (radial_moment n).1
  exact ⟨h.1,h.2.trans (radial_moment n).2⟩

theorem proj_cont (v : I → ℂ) : Continuous (proj v) :=
  continuous_const.dotProduct continuous_id

theorem U_bound {x t : ℝ} (hx : 0 ≤ x) : U x t ≤ exp 1 * max 1 t := by
  unfold U
  split
  next h =>
    have he : x*t/(1+x) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    apply le_trans (div_le_self (exp_pos _).le (by linarith : 1 ≤ 1+x))
    exact (exp_le_exp.mpr he).trans (le_mul_of_one_le_right (exp_pos _).le (le_max_left _ _))
  next h =>
    have hp : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans (lt_of_not_ge h)) hx
    have he : exp (1/(1+x)) ≤ exp 1 := exp_le_exp.mpr
      (div_le_self zero_le_one (by linarith))
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = exp (1/(1+x)) * t * x := by ring
      _ ≤ exp 1 * max 1 t * (1+x) := by
        apply mul_le_mul _ (by linarith) hx (by positivity)
        exact mul_le_mul he (le_max_right _ _) hp.le (exp_pos _).le

variable {K : Type} [Fintype K]

theorem dominated_product (v : K → I → ℂ) (hv : ∀ i, square (v i) = 1)
    (f : K → (I → ℂ) → ℝ) (hc : ∀ i, Continuous (f i)) (hn : ∀ i z, 0 ≤ f i z)
    (hb : ∀ i z, f i z ≤ exp 1 * max 1 (‖proj (v i) z‖^2)) :
    Integrable (fun z => (∏ i, f i z) * gaussian z) := by
  let n := Fintype.card K
  have h := integrable_finsetSum (s := Finset.univ) fun i _ =>
    (projection_moment (hv i) n).1
  refine Integrable.mono' ((gaussian_integrable.add h).const_mul (exp 1 ^ n))
    (((continuous_finsetProd _ fun i _ => hc i).mul gaussian_cont).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _ => hn i z))
    (gaussian_pos z).le)]
  simp only [Pi.add_apply,← Finset.sum_mul,← one_add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gaussian_pos z).le
  have aux (i : K) : 0 ≤ (‖proj (v i) z‖^2)^n := by positivity
  by_cases h0 : Nonempty K
  · obtain ⟨j,_,hm⟩ := Finset.univ.exists_max_image
      (fun i => ‖proj (v i) z‖^2) Finset.univ_nonempty
    refine (Finset.prod_le_prod₀ (fun i _ => hn i z) (fun i hi =>
      (hb i z).trans (mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (hm i hi)) (exp_pos _).le))).trans ?_
    rw [Finset.prod_const,mul_pow,Finset.card_univ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases max_choice 1 (‖proj (v j) z‖^2) with e|e
    · rw [e,one_pow]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => aux i)
    rw [e]
    exact le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun i _ => aux i) (Finset.mem_univ j))
  have : IsEmpty K := not_nonempty_iff.mp h0
  simp [n]

end Tilt
end Lieb
