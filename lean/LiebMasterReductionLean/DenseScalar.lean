module

public import LiebMasterReductionLean.DenseCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Panels
open Real

def densePolynomial (x : ℝ) :=
  113*x^4/500 - 52467*x^3/50000 + 108337*x^2/50000 - 8577431*x/5000000 + 2412169/5000000

theorem dense_polynomial {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    0 ≤ densePolynomial x := by
  rcases le_total x (2/3) with he|he
  · have h₁ := sub_nonneg.mpr he
    have hh : densePolynomial x =
      (195385689/80000000)*(2/3-x)^4 + (159180741/40000000)*x*(2/3-x)^3 +
      (21597939/10000000)*x^2*(2/3-x)^2 + (23052267/40000000)*x^3*(2/3-x) +
      (2875363/16000000)*x^4 := by unfold densePolynomial; ring
    rw [hh]
    positivity
  have h₁ := sub_nonneg.mpr he
  have h₂ := sub_nonneg.mpr hu
  have hh : densePolynomial x =
    (2875363/1000000)*(1-x)^4 + (63208623/5000000)*(x-2/3)*(1-x)^3 +
    (133547679/5000000)*(x-2/3)^2*(1-x)^2 + (128276649/5000000)*(x-2/3)^3*(1-x) +
    (22345389/2500000)*(x-2/3)^4 := by unfold densePolynomial; ring
  rw [hh]
  positivity

theorem log_ratio {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    log x ≤ 2*(x-1)/(x+1) := by
  have he := log_rational (sub_nonneg.mpr (one_le_inv₀ hx |>.mpr hu))
  rw [add_sub_cancel,Real.log_inv] at he
  have hh : 2*(x⁻¹-1)/(2+(x⁻¹-1)) = -(2*(x-1)/(x+1)) := by
    rw [show 2+(x⁻¹-1) = x⁻¹+1 by ring]
    field_simp
    ring
  rw [hh] at he
  linarith

theorem dense_scalar {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    0.15 ≤ log (x+2.41) - 0.578 - x*J (2.41/x) := by
  have hm : 1.226 + (x-1)/(x+2.41) ≤ log (x+2.41) := by
    have he := Reveal.log_tangent (by positivity : 0 < 1+(2.41:ℝ)) (by positivity : 0 < x+2.41)
    have hq : (x-1)/(x+2.41) = 1-(1+2.41)/(x+2.41) := by field_simp; ring
    rw [hq]
    linarith only [he,anchor.1]
  have he : log (x+2.41) - 0.578 - x*J (2.41/x) =
      (1+x^2/2.41)*log (x+2.41) - x^2/2.41*log x - x - 0.578 := by
    rw [J,show 1+2.41/x = (x+2.41)/x by field_simp,Real.log_div (by positivity) hx.ne']
    field_simp
    ring
  rw [he]
  refine le_trans ?_ (sub_le_sub (sub_le_sub
    (sub_le_sub (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+x^2/2.41))
    (mul_le_mul_of_nonneg_left (log_ratio hx hu) (by positivity : 0 ≤ x^2/2.41))) le_rfl) le_rfl)
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (2.41:ℝ)*(x+1)*(x+2.41))
  refine (dense_polynomial hx hu).trans_eq ?_
  unfold densePolynomial
  field_simp
  ring


theorem dense_variance {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) {v : Fin 4 → ℝ}
    (hv : ∀ k, 0 < v k) (he : (x+2.41)^4 ≤ ∏ k, (x*(1+v k))) :
    0.6 ≤ ∑ k, (phi (v k) - x*J (v k) + log x) := by
  let t := (2.41:ℝ)/x
  have ht : 0 < t := by unfold t; positivity
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_prod (fun k _ => by have := hv k; positivity),Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hh (k) : 0.15 + (1-x*jSlope t)*(log (x*(1+v k))-log (x+2.41)) ≤
      phi (v k) - x*J (v k) + log x := by
    have hs := supportJ ht (hv k)
    unfold remainderJ at hs
    have hlog : log (x+2.41) = log x + log (1+t) := by
      rw [← Real.log_mul hx.ne' (by positivity),mul_add,mul_one]
      rw [show x*t = 2.41 from mul_div_cancel₀ _ hx.ne']
    have hm : 0.15 ≤ log (x+2.41) - 0.578 - x*J t := dense_scalar hx hu
    rw [Real.log_mul hx.ne' (add_pos zero_lt_one (hv k)).ne']
    rw [hlog] at hm ⊢
    linarith only [hm,phi_floor (hv k).le,mul_le_mul_of_nonneg_left hs hx.le]
  have hn : 0 ≤ 1-x*jSlope t := sub_nonneg.mpr
    ((mul_le_of_le_one_left (jSlope_nonneg ht) hu).trans ((jSlope_le ht).trans (by norm_num)))
  have hh' := Finset.sum_le_sum (s:=Finset.univ) fun k _ => hh k
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hh'
  norm_num only [Nat.cast_ofNat] at hh'
  linarith only [hh',mul_nonneg hn (sub_nonneg.mpr hl)]

end Panels
end Lieb
