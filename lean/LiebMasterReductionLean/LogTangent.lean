module

public import LiebMasterReductionLean.PairReciprocal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Panels
open Real

def remainderJ (x t : ℝ) := jSlope x * log (1+t) - J t

theorem remainderJ_deriv (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (remainderJ x) ((jSlope x - jSlope t)/(1+t)) t := by
  have h := ((((hasDerivAt_id' t).const_add 1).log
    (by change 1+t ≠ 0; positivity)).const_mul (jSlope x)).sub (J_deriv ht)
  convert h using 1
  · rfl
  · ring

theorem supportJ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : remainderJ x x ≤ remainderJ x y := by
  rcases le_total x y with h|h
  · have hm : MonotoneOn (remainderJ x) (Set.Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t ht => (remainderJ_deriv x (hx.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (remainderJ_deriv x (hx.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : x ≤ t := interior_subset ht
      have hp := hx.trans_le ht'
      rw [(remainderJ_deriv x hp).deriv]
      exact div_nonneg (sub_nonneg.mpr (jSlope_anti hx hp ht')) (by positivity)
    exact hm (Set.mem_Ici.mpr le_rfl) h h
  have hm : AntitoneOn (remainderJ x) (Set.Icc y x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (remainderJ_deriv x (hy.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (remainderJ_deriv x (hy.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hp := hy.trans_le (interior_subset ht).1
    rw [(remainderJ_deriv x hp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (jSlope_anti hp hx (interior_subset ht).2)) (by positivity)
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h


theorem phi_floor {v : ℝ} (hv : 0 ≤ v) : log (1+v) - 0.578 ≤ phi v := by
  refine le_trans ?_ (phi_large hv)
  have ht : 1/(1+v) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hh := pow_le_pow_of_le_one (by positivity : 0 ≤ 1/(1+v)) ht (by decide : 3 ≤ 5)
  unfold floorLarge correction
  linarith only [hh, sq_nonneg (1/(1+v)),pow_nonneg (by positivity : 0 ≤ 1/(1+v)) 3]

theorem shifted_gain {x t m v : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hv : 0 < v) (ht : 0 < t)
    (hs : jSlope t ≤ m) (hj : J t ≤ m) :
    log (1+t) - 0.578 - m +
      (1-x*jSlope t)*(log (x*(1+v))-log (1+t)) ≤
    phi v - x*J v + log x := by
  have hh := supportJ ht hv
  unfold remainderJ at hh
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hi
  have hp := mul_le_mul_of_nonneg_left hi hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at hp
  rw [Real.log_mul hx.ne' (by positivity)]
  linarith only [phi_floor hv.le, mul_le_mul_of_nonneg_left hh hx.le,
    mul_le_mul_of_nonneg_left hj hx.le, mul_le_mul_of_nonneg_right hp (jSlope_nonneg ht),
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu)]

theorem uniform_gain {n : ℕ} {x t m : ℝ} {v : Fin n → ℝ}
    (hx : 0 < x) (hu : x ≤ 1) (hv : ∀ k, 0 < v k) (ht : 0 < t)
    (hs : jSlope t ≤ m) (hj : J t ≤ m) (he : (1+t)^n ≤ ∏ k, (x*(1+v k))) :
    n * (log (1+t) - 0.578 - m) ≤ ∑ k, (phi (v k) - x*J (v k) + log x) := by
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_prod (fun k _ => by have := hv k; positivity),Real.log_pow] at hl
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun k _ => shifted_gain hx hu (hv k) ht hs hj
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,nsmul_eq_mul] at hh
  have hn : 0 ≤ 1-x*jSlope t := sub_nonneg.mpr
    ((mul_le_of_le_one_left (jSlope_nonneg ht) hu).trans ((jSlope_le ht).trans (by norm_num)))
  exact (le_add_of_nonneg_right (mul_nonneg hn (sub_nonneg.mpr hl))).trans hh


theorem anchor : 1.226 ≤ log (1+2.41) ∧ log (1+2.41) ≤ 1.3 := by
  constructor
  · rw [← neg_neg (log (1+2.41)),← Real.log_inv]
    apply log_cut (37609282/1000000000) <;> norm_num [Finset.sum_range_succ]
  rw [log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.3) 4)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem signal {x : ℝ} {v : Fin 4 → ℝ} (hx : 0 < x) (hu : x ≤ 1)
    (hv : ∀ k, 0 < v k) (he : 3.41^4 ≤ ∏ k, (x*(1+v k))) :
    0.6 ≤ ∑ k, (phi (v k) - x*J (v k) + log x) := by
  have hs : jSlope 2.41 ≤ 0.493 := by unfold jSlope; rw [div_le_iff₀ (by norm_num)]; linarith only [anchor.2]
  have hj : J 2.41 ≤ 0.493 := by unfold J; rw [div_le_iff₀ (by norm_num)]; linarith only [anchor.1]
  rw [show (3.41 : ℝ) = 1+2.41 by norm_num] at he
  refine le_trans ?_ (uniform_gain hx hu hv (by norm_num) hs hj he)
  norm_num only [Nat.cast_ofNat]
  linarith only [anchor.1]

end Panels
end Lieb
