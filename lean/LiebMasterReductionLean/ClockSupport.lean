module

public import LiebMasterReductionLean.ClockAxis

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
def bonus (q : ℝ) := min (0.42*q) 1.2
def target (q : ℝ) := min (0.44*q) 1.3
def Supported (f : ℝ → ℝ) :=
  ∀ y, 0 ≤ y → ∃ m : ℝ, 0 ≤ m ∧ target y ≤ m*y ∧ ∀ x, 0 ≤ x → f x ≤ f y + m*(x-y)

theorem bonus_nn {q : ℝ} (hq : 0 ≤ q) : 0 ≤ bonus q := le_min (by positivity) (by norm_num)

theorem bonus_mono : Monotone bonus := fun _ _ h =>
  min_le_min (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl

theorem guard {x y : ℝ} (hx : 0 ≤ x) (he : x ≤ y) : 1.04*bonus x ≤ target y := by
  unfold bonus target
  exact le_min (by linarith only [hx,he,min_le_left (0.42*x) (1.2:ℝ)])
    (by linarith only [min_le_right (0.42*x) (1.2:ℝ)])

namespace Supported
variable {f : ℝ → ℝ} {x y : ℝ} (h : Supported f)
include h

theorem mono : MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy he
  obtain ⟨m,hm,_,hh⟩ := h y hy
  exact (hh _ hx).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr he)))

theorem concave : ConcaveOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb he
  simp only [smul_eq_mul]
  have h₁ : 0 ≤ x := hx
  have h₂ : 0 ≤ y := hy
  obtain ⟨m,_,_,hh⟩ := h (a*x+b*y) (by positivity)
  have hz : f (a*x+b*y) = (a+b)*f (a*x+b*y) := by rw [he,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (hh x h₁) ha,
    mul_le_mul_of_nonneg_left (hh y h₂) hb,hz,
    congrArg (fun t => t*m*(a*x+b*y)) he]

theorem step (hx : 0 < x) (he : x ≤ y) (hu : y ≤ 1.04*x) :
    f x + bonus x*(log y-log x) ≤ f y := by
  have hp := hx.trans_le he
  obtain ⟨m,hm,hh,hs⟩ := h y hp.le
  have hb : bonus x ≤ m*x := by
    linarith only [guard hx.le he,hh,mul_le_mul_of_nonneg_left hu hm]
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at hl
  have ht : y/x-1 = (y-x)/x := by field_simp
  rw [ht] at hl
  have h₁ := (mul_le_mul_of_nonneg_left hl (bonus_nn hx.le)).trans
    (mul_le_mul_of_nonneg_right hb (div_nonneg (sub_nonneg.mpr he) hx.le))
  rw [mul_assoc,mul_div_cancel₀ _ hx.ne'] at h₁
  linarith only [h₁,hs x hx.le]

end Supported

end Clock
end Lieb
