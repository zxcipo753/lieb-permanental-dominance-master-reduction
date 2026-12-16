module

public import LiebMasterReductionLean.RadialPanels

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
variable {x y r : ℝ}

def residual (x y : ℝ) := phi y - phiSlope x * log (1+y)

theorem residual_deriv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (residual x) ((phiSlope y - phiSlope x)/(1+y)) y := by
  have h := (phi_deriv hy.le).sub ((((hasDerivAt_id' y).const_add 1).log
    (by change 1+y ≠ 0; positivity)).const_mul (phiSlope x))
  convert h using 1
  · rfl
  ring

theorem residual_min (hx : 0 < x) (hy : 0 < y) :
    residual x x ≤ residual x y := by
  rcases le_total x y with h|h
  · have hm : MonotoneOn (residual x) (Set.Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t ht => (residual_deriv x (hx.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (residual_deriv x
          (hx.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : x ≤ t := interior_subset ht
      have hp := hx.trans_le ht'
      rw [(residual_deriv x hp).deriv]
      exact div_nonneg (sub_nonneg.mpr (phiSlope_mono hx hp ht')) (by positivity)
    exact hm (Set.mem_Ici.mpr le_rfl) h h
  have hm : AntitoneOn (residual x) (Set.Icc y x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (residual_deriv x (hy.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (residual_deriv x
        (hy.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hp := hy.trans_le (interior_subset ht).1
    rw [(residual_deriv x hp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (phiSlope_mono hp hx (interior_subset ht).2)) (by positivity)
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem lower_line (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) :
    phi x - r*J x + (phiSlope x-r*jSlope x)*(log (1+y) - log (1+x)) ≤ phi y-r*J y := by
  have h₁ := residual_min hx hy
  have h₂ := supportJ hx hy
  unfold residual at h₁
  unfold remainderJ at h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hr]

theorem product_line {v : Fin 2 → ℝ} (hx : 0 < x) (hv : ∀ i, 0 < v i) (hr : 0 ≤ r)
    (hder : r*jSlope x ≤ phiSlope x) (hh : (1+x)^2 ≤ ∏ i, (1+v i)) :
    2*(phi x - r*J x) ≤ ∑ i, (phi (v i)-r*J (v i)) := by
  have h := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Real.log_prod (fun i _ => (by have := hv i; positivity))] at h
  norm_num only [Nat.cast_ofNat] at h
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => lower_line hx (hv i) hr
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at he
  norm_num only [Nat.cast_ofNat] at he
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hder) (sub_nonneg.mpr h))).trans he

theorem high_slope (hx : 2 ≤ x) (hr : 0 ≤ r) (hu : r ≤ 1.21) :
    r*jSlope x ≤ phiSlope x := by
  have h : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left (jSlope_le h) hr).trans
    (le_trans ?_ (phiSlope_lower h.le))
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Radial
end Lieb
