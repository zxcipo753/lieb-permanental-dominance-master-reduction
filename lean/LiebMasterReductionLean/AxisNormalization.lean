module

public import LiebMasterReductionLean.AxisPairs

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def minorAxis (A : Pack 4 b) (x : Index b) :=
  (1-‖block (split A) (label x) (label x) 0 1‖) / √(2*p A x)

def D (A : Pack 4 b) (x y : Index b) :=
  1 + 2*w A x y ^ 2 + 2*max (w A x y - 2*min (minorAxis A x) (minorAxis A y)) 0 ^ 2

def psi (A : Pack 4 b) (x y : Index b) :=
  if x = y then (0:ℝ) else w A x y ^ 2 / D A x y ^ (1/3:ℝ)

theorem minor_scaled (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (x y : Index b) :
    2 * minorAxis A x =
      (1-‖block (split A) (label x) (label x) 0 1‖)*√(2*p A y) / (√(p A x)*√(p A y)) := by
  have hx := sqrt_pos.mpr (p_pos hp hu x)
  have hy := sqrt_pos.mpr (p_pos hp hu y)
  rw [minorAxis,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem max_scaled {u v t : ℝ} (ht : 0 < t) :
    max (u/t - v/t) 0 = max (u-v) 0 / t := by
  rw [← sub_div,div_eq_mul_inv,div_eq_mul_inv,
    max_mul_of_nonneg _ _ (inv_nonneg.mpr ht.le),zero_mul]

theorem scalar_div {z t v H : ℝ} (ht : 0 < t)
    (h : t^2+(2*z^2+2*(max (z-v) 0)^2) ≤ H) :
    1 + 2*(z/t)^2 + 2*max (z/t-v/t) 0 ^ 2 ≤ H / t^2 := by
  rw [max_scaled ht,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
    add_assoc,← add_div,add_div' _ _ _ (pow_pos ht 2).ne',one_mul]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem endpoint (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {x y : Index b} (h : x ≠ y) :
    1 + 2*w A x y ^ 2 + 2*max (w A x y - 2*minorAxis A x) 0 ^ 2 ≤ exp (6 * edgeLog A x y) := by
  have hx := p_pos hp hu x
  have hy := p_pos hp hu y
  have he : (√(p A x)*√(p A y))^2 = p A x * p A y := by
    rw [mul_pow,sq_sqrt hx.le,sq_sqrt hy.le]
  rw [edge_value hp hu h,← he,minor_scaled hp hu x y,w]
  apply scalar_div (mul_pos (sqrt_pos.mpr hx) (sqrt_pos.mpr hy))
  rw [he]
  exact Axis.one_endpoint (A:=split A) (hp.submatrix _) (fun _ => hu _) (label.injective.ne h)

theorem D_le (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) {x y : Index b} (h : x ≠ y) :
    D A x y ≤ exp (6 * edgeLog A x y) := by
  unfold D
  rcases le_total (minorAxis A x) (minorAxis A y) with he|he
  · rw [min_eq_left he]
    exact endpoint hp hu h
  rw [min_eq_right he,edge_symm A y x,w_symm hp y x]
  exact endpoint hp hu h.symm

end Duo
end Lieb
