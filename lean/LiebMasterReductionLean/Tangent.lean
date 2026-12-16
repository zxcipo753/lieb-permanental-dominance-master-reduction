module

public import LiebMasterReductionLean.Slope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Panels
open Real Balance

def slope (x t : ℝ) := phiSlope t - coefficient x * jSlope t
def adjusted (x t : ℝ) := phi t - coefficient x * J t
def delta (x t : ℝ) := adjusted x t - slope x x * log (1+t)

theorem slope_mono {x : ℝ} (hx : 0 ≤ x) : MonotoneOn (slope x) (Set.Ioi 0) := by
  intro a ha b hb he
  exact sub_le_sub (phiSlope_mono ha hb he)
    (mul_le_mul_of_nonneg_left (jSlope_anti ha hb he) (coefficient_nonneg hx))

theorem slope_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ slope x x := by
  refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (jSlope_le hx)
    (coefficient_nonneg hx.le)).trans (le_trans ?_ (phiSlope_lower hx.le)))
  have he : coefficient x ≤ x := by
    linarith only [coefficient_identity hx.le,mul_nonneg (radius_nonneg hx.le)
      (coefficient_nonneg hx.le)]
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right (coefficient_le hx.le) hx.le]

theorem delta_deriv (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (delta x) ((slope x t - slope x x)/(1+t)) t := by
  have h := ((phi_deriv ht.le).sub ((J_deriv ht).const_mul (coefficient x))).sub
    ((((hasDerivAt_id' t).const_add 1).log (by change 1+t ≠ 0; positivity)).const_mul (slope x x))
  convert h using 1
  · rfl
  · unfold slope
    ring

theorem support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : delta x x ≤ delta x y := by
  rcases le_total x y with h|h
  · have hm : MonotoneOn (delta x) (Set.Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t ht => (delta_deriv x (hx.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (delta_deriv x (hx.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : x ≤ t := interior_subset ht
      have hp := hx.trans_le ht'
      rw [(delta_deriv x hp).deriv]
      exact div_nonneg (sub_nonneg.mpr (slope_mono hx.le hx hp ht')) (by positivity)
    exact hm (Set.mem_Ici.mpr le_rfl) h h
  have hm : AntitoneOn (delta x) (Set.Icc y x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (delta_deriv x (hy.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (delta_deriv x (hy.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hp := hy.trans_le (interior_subset ht).1
    rw [(delta_deriv x hp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (slope_mono hx.le hp hx (interior_subset ht).2)) (by positivity)
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem packet_average {n : ℕ} {x : ℝ} (hx : 0 ≤ x) {v : Fin n → ℝ}
    (hv : ∀ k, coefficient x ≤ v k) (hprod : (1+x)^n ≤ ∏ k, (1+v k)) :
    n*(phi x - cost x) ≤ ∑ k, (phi (v k) - coefficient x * J (v k)) := by
  rw [cost_eq hx]
  rcases hx.eq_or_lt with he|hp
  · subst x
    simp only [coefficient,zero_div,zero_mul,sub_zero,phi_zero,mul_zero] at hv ⊢
    exact Finset.sum_nonneg fun k _ => phi_nonneg (hv k)
  have hp' (k) := (coefficient_pos hp).trans_le (hv k)
  have hl := Real.log_le_log (by positivity) hprod
  rw [Real.log_prod (fun k _ => (by have := hp' k; positivity)),Real.log_pow] at hl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => support hp (hp' k)
  simp only [delta, adjusted, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs ⊢
  linarith only [hs, mul_le_mul_of_nonneg_left hl (slope_nonneg hp)]

end Panels
end Lieb
