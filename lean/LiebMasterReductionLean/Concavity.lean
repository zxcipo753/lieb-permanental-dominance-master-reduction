module

public import LiebMasterReductionLean.Slope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Panels
open Real

theorem jSlope_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ jSlope x := by
  have h := (div_le_iff₀ (by positivity : 0 < 2+x)).mp (log_rational hx.le)
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+x)
  unfold jSlope
  apply div_nonneg _ (sq_nonneg x)
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 2+x)
  linarith only [h',sq_nonneg x]

def rate (x : ℝ) := if x = 0 then 1/2 else jSlope x / (1+x)

theorem rate_anti : AntitoneOn rate (Set.Ioi 0) := by
  intro x hx y hy he
  have hp : 0 < x := hx
  have hq : 0 < y := hy
  rw [rate,rate,ite_eq_right hp.ne',ite_eq_right hq.ne']
  exact div_le_div₀ (jSlope_nonneg hp) (jSlope_anti hx hy he)
    (by positivity) (add_le_add_right he _)

def errorJ (x y : ℝ) := J y - rate x * y

theorem errorJ_deriv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (errorJ x) (rate y - rate x) y := by
  rw [show rate y = jSlope y / (1+y) from ite_eq_right hy.ne']
  convert (J_deriv hy).sub ((hasDerivAt_id' y).const_mul (rate x)) using 1
  · rfl
  · rw [mul_one]

theorem J_le_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    J y ≤ J x + rate x * (y-x) := by
  rcases hx.eq_or_lt with h|hp
  · subst x
    rcases hy.eq_or_lt with h|hq
    · subst y; simp
    rw [show rate 0 = 1/2 from ite_eq_left rfl]
    simp only [J,div_zero,zero_add,sub_zero]
    have hl := (div_le_iff₀ (by positivity : 0 < 2+y)).mp (log_rational hq.le)
    field_simp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2+y)
    linarith only [hl, pow_nonneg hq.le 3]
  rcases hy.eq_or_lt with h|hq
  · subst y
    simp only [rate,ite_eq_right hp.ne',J,div_zero,zero_sub,jSlope]
    have hl := log_gap hx
    rw [Balance.radius] at hl
    field_simp at hl ⊢
    linarith only [hl]
  suffices errorJ x y ≤ errorJ x x by unfold errorJ at this; linarith only [this]
  rcases le_total x y with h|h
  · have hm : AntitoneOn (errorJ x) (Set.Ici x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t ht => (errorJ_deriv x (hp.trans_le ht)).continuousAt.continuousWithinAt)
        (fun t ht => (errorJ_deriv x (hp.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : x ≤ t := interior_subset ht
      rw [(errorJ_deriv x (hp.trans_le ht')).deriv]
      exact sub_nonpos.mpr (rate_anti hp (hp.trans_le ht') ht')
    exact hm (Set.mem_Ici.mpr le_rfl) h h
  have hm : MonotoneOn (errorJ x) (Set.Icc y x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (errorJ_deriv x (hq.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (errorJ_deriv x (hq.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hq' := hq.trans_le (interior_subset ht).1
    rw [(errorJ_deriv x hq').deriv]
    exact sub_nonneg.mpr (rate_anti hq' hp (interior_subset ht).2)
  exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem J_average {I : Type} [Fintype I] (w a : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (hu : ∑ i, w i = 1) :
    ∑ i, w i * J (a i) ≤ J (∑ i, w i * a i) := by
  let x := ∑ i, w i * a i
  have hx : 0 ≤ x := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (J_le_tangent hx (ha i)) (hw i)
  simp only [mul_add, mul_left_comm (w _) (rate x), Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, one_mul] at h
  simpa only [x,sub_self,mul_zero,add_zero] using h

end Panels
end Lieb
