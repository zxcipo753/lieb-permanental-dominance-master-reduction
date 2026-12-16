module

public import LiebMasterReductionLean.WeakParameters

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
variable {s d w p : ℝ}

theorem sixth {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 0.74) :
    (1+x/10)^6 ≤ 1+0.8*x := by
  let y := 1+x/10
  have hy : 0 ≤ y := by unfold y; positivity
  have ht' : y ≤ 1.074 := by unfold y; linarith
  have hh : y^5+y^4+y^3+y^2+y+1 ≤ 8 := by
    refine le_trans (b:=(1.074:ℝ)^5+1.074^4+1.074^3+1.074^2+1.074+1) (by gcongr) (by norm_num)
  have he : (1+x/10)^6 = 1 + x/10*(y^5+y^4+y^3+y^2+y+1) := by unfold y; ring
  linarith only [he,mul_le_mul_of_nonneg_left hh hx]

theorem price_mono {x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hh : x ≤ y) (hy : y ≤ 0.93) :
    price d x ≤ price d y := by
  by_cases ht : y = 0
  · rw [le_antisymm (hh.trans_eq ht) hx,ht]
  have h : price d x ≤ price d y/y*x+0 :=
    chord hd le_rfl hy hx hh (by simp [price]) (by rw [div_mul_cancel₀ _ ht,add_zero])
  rw [add_zero] at h
  have hp : 0 ≤ price d y := div_nonneg (sq_nonneg _) (T_pos d y).le
  exact h.trans ((mul_le_mul_of_nonneg_left hh (div_nonneg hp (hx.trans hh))).trans_eq
    (div_mul_cancel₀ _ ht))

namespace Params
variable (h : Params s d)
include h

theorem denominator : f (max (s-2*d) 0)^6 * (1+2*s^2) ≤ D d (H s d) := by
  let y := max (s-2*d) 0
  have hy : 0 ≤ y := le_max_right _ _
  have hv : y ≤ s := max_le (by linarith [h.dp]) h.pos.le
  have hu : y ≤ max (H s d - 2*d) 0 := max_le_max (sub_le_sub_right h.H_lower _) le_rfl
  have he := mul_le_mul_of_nonneg_right
    (sixth (sq_nonneg y) ((pow_le_pow_left₀ hy hv 2).trans h.ss))
    (show 0 ≤ 1+2*s^2 by positivity)
  change (1+y^2/10)^6 * (1+2*s^2) ≤ _
  unfold D
  linarith only [he,pow_le_pow_left₀ hy hu 2,pow_le_pow_left₀ h.pos.le h.H_lower 2,
    mul_le_mul_of_nonneg_right h.ss (sq_nonneg y),sq_nonneg y]

theorem anchor : price d (H s d) ≤ phi s := by
  have hs := h.pos
  have ht := T_pos d (H s d)
  rw [price,phi,min_eq_left (by linarith [h.hi] : s ≤ 1), div_le_div_iff₀ ht (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [mul_pow,mul_pow,root_cube (by positivity),T_cube,← pow_mul]
  have he := mul_le_mul_of_nonneg_left h.denominator (show 0 ≤ s^6 by positivity)
  rw [show H s d ^ (2*3) = s^6 * f (max (s-2*d) 0)^6 by rw [H,mul_pow]]
  linarith only [he]

theorem transfer (hw : 0 ≤ w) (he : p ≤ price d w) (hp : p ≤ phi s) :
    p*H s d ≤ w * phi s := by
  rcases le_total (H s d) w with hh|hh
  · exact (mul_le_mul hp hh h.H_pos.le (phi_pos h.pos).le).trans_eq (mul_comm _ _)
  have hb : price d w ≤ (phi s/H s d)*w+0 :=
    chord h.dp.le le_rfl h.H_small hw hh (by simp [price])
      (by rw [div_mul_cancel₀ _ h.H_pos.ne',add_zero]; exact h.anchor)
  have h₀ := he.trans hb
  rw [add_zero,div_mul_eq_mul_div,le_div_iff₀ h.H_pos,mul_comm (phi s)] at h₀
  exact h₀

theorem tilted (hw : 0 ≤ w) (he : p ≤ price d w) (hp : p ≤ phi s) :
    (H s d-beta s d*d)*p ≤ (w-beta s d*min d w)*phi s := by
  rcases le_total w d with hl|hl
  · rw [min_eq_right hl]
    have hv : price d w ≤ w*d :=
      (div_le_self (sq_nonneg _) (T_one d w)).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hl hw)
    have h₁ := mul_le_mul_of_nonneg_left (he.trans hv) h.budget_pos.le
    have h₂ := mul_le_mul_of_nonneg_left h.eta_lower
      (mul_nonneg h.budget_pos.le hw)
    linarith only [h₁,h₂,congrArg (fun z => z*w*phi s) h.identity]
  rw [min_eq_left hl]
  rcases le_total (H s d) w with hh|hh
  · exact mul_le_mul_of_nonneg_left hp h.budget_pos.le |>.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hh _) (phi_pos h.pos).le)
  have hb : price d w ≤ phi s/(H s d-beta s d*d)*w +
      -(beta s d*d*phi s/(H s d-beta s d*d)) := by
    refine chord h.dp.le h.dp.le h.H_small hl hh ?_ ?_
    · have hv : price d d ≤ d^2 := div_le_self (sq_nonneg _) (T_one d d)
      refine hv.trans ?_
      rw [div_mul_eq_mul_div,← sub_eq_add_neg,← sub_div,le_div_iff₀ h.budget_pos]
      linarith only [mul_le_mul_of_nonneg_left h.eta_lower (mul_nonneg h.dp.le h.budget_pos.le),
        congrArg (fun z => z*d*phi s) h.identity]
    refine h.anchor.trans ?_
    rw [div_mul_eq_mul_div,← sub_eq_add_neg,← sub_div,le_div_iff₀ h.budget_pos]; linarith
  have hv := he.trans hb
  rw [div_mul_eq_mul_div,← sub_eq_add_neg,← sub_div,le_div_iff₀ h.budget_pos] at hv
  linarith only [hv]

end Params

end WeakAxis
end Lieb
