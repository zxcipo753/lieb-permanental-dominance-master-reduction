module

public import LiebMasterReductionLean.GridGain
public import LiebMasterReductionLean.MinorBound

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow
open Real Route Discount
variable {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}

def rate (x : ℝ) := if x ≤ 0.375 then 10/7*x^2 else max (0.55*x) (1.1*x^2)
def charge (x : ℝ) := max 0.3 (0.8*x) * rate x

theorem rate_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rate x := by
  unfold rate
  split <;> positivity

theorem charge_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ charge x :=
  mul_nonneg (le_max_of_le_left (by norm_num)) (rate_nn hx)

theorem rate_low {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : y ≤ x)
    (hw : y^2+w ≤ 0.3) : y^2+w*rate x ≤ rate x := by
  have hr := mul_le_mul_of_nonneg_right hw (rate_nn hx)
  have hh := pow_le_pow_left₀ hy he 2
  have hg : 0.55*y ≤ 0.55*x := by linarith
  unfold rate at hr ⊢
  by_cases hz : x ≤ 0.375 <;> simp only [hz,↓reduceIte] at hr ⊢
  next => linarith only [hh,hr,mul_nonneg (sq_nonneg y) (sq_nonneg x)]
  next =>
    by_cases h : 0.5 ≤ y
    · have ht : 1.1*y^2 ≤ max (0.55*x) (1.1*x^2) :=
        le_max_of_le_right (by linarith only [hh])
      linarith only [hr,mul_le_mul_of_nonneg_left ht (sq_nonneg y),ht,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 2) (sq_nonneg y),sq_nonneg y]
    · have ht := hg.trans (le_max_left _ (1.1*x^2))
      have hk : 0 ≤ (0.5-y)*y*(0.725-0.55*y) :=
        mul_nonneg (mul_nonneg (by linarith) hy) (by linarith)
      linarith only [hr,mul_le_mul_of_nonneg_left ht (sq_nonneg y),ht,hk,hy,sq_nonneg y]

theorem rate_sqrt {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : y ≤ x) (hu : y ≤ 0.8)
    (hr : y^2+w ≤ 0.8*x) (hw : w ≤ (0.8-y)^2) : y^2+w*rate x ≤ rate x := by
  by_cases h : x ≤ 0.375
  · exact rate_low hx hy he (by linarith)
  have hv : 0 ≤ 1-w := by nlinarith
  unfold rate
  rw [ite_eq_right h]
  by_cases hs : y ≤ 0.5
  · have ht : 0.55*y ≤ max (0.55*x) (1.1*x^2) := le_max_of_le_left (by linarith)
    have hk := mul_nonneg (sub_nonneg.mpr hs) hy
    linarith only [mul_le_mul_of_nonneg_right ht hv,mul_le_mul_of_nonneg_right hw hy,
      mul_nonneg hk hy,hk,hy]
  have ht : 1.1*y^2 ≤ max (0.55*x) (1.1*x^2) :=
    le_max_of_le_right (by linarith only [pow_le_pow_left₀ hy he 2])
  have hh : w ≤ 0.09 := hw.trans (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_right ht hv,mul_le_mul_of_nonneg_right hh (sq_nonneg y),
    sq_nonneg y]

end SparseRow
end Lieb
