module

public import LiebMasterReductionLean.QuartetPrice

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def z₁ (e : Edges) := N e.p + N e.a
def z₂ (e : Edges) := N e.q + N e.b
def z₃ (e : Edges) := N e.r + N e.c
def V (e : Edges) :=
  (z₁ e - S e/3)^2 + (z₂ e - S e/3)^2 + (z₃ e - S e/3)^2

theorem N_re (z : ℂ) : z.re^2 ≤ N z := by
  unfold N
  exact (sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _)))

theorem N_mul (x y : ℂ) : N (x*y) = N x * N y := by rw [N,N,N,norm_mul,mul_pow]

theorem cauchy_two (x y a b : ℂ) :
    N (x*a+y*b) ≤ (N x+N y)*(N a+N b) := by
  have he : N (x*a+y*b) + N (x*star b-y*star a) = (N x+N y)*(N a+N b) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_mul,N_cast,star_add,star_mul,star_sub,star_star]
    ring
  linarith only [he,N_nonneg (x*star b-y*star a)]

theorem opposite_mul (x y : ℂ) : 2*‖x‖*‖y‖ ≤ N x + N y := by
  unfold N
  linarith only [sq_nonneg (‖x‖-‖y‖)]

def leftCoeff (e : Edges) (w : ℂ) :=
  w * star e.b * star e.p + star w * star e.q * star e.a

def rightCoeff (e : Edges) (w : ℂ) :=
  w * e.p * star e.q + star w * star e.b * e.a

theorem triangle_re (e : Edges) (w : ℂ) :
    (w*T e).re = (e.r * leftCoeff e w + e.c * rightCoeff e w).re := by
  have he : w*T e + star (w*T e) =
      (e.r * leftCoeff e w + e.c * rightCoeff e w) +
        star (e.r * leftCoeff e w + e.c * rightCoeff e w) := by
    simp only [T,leftCoeff,rightCoeff,star_add,star_mul,star_star]
    ring
  rw [← twice_re,← twice_re,Complex.ofReal_inj] at he
  linarith

theorem triangle_coeff (e : Edges) (w : ℂ) :
    N (leftCoeff e w) + N (rightCoeff e w) = N w*z₁ e*z₂ e +
      (2*(w^2).re)*(2*(e.p * star e.q * e.b * star e.a).re) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul (2*_ ) (2*_ ),twice_re,twice_re]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,z₁,z₂,N_cast,leftCoeff,rightCoeff,
    star_add,star_mul,star_star,star_pow]
  ring

theorem root_norm {w : ℂ} (hw : w^2+w+1=0) : N w = 1 := by
  apply Complex.ofReal_injective
  rw [N_cast,← (primitive hw).2.2,Complex.ofReal_one]
  linear_combination (w-1)*hw

theorem triangle_bound (e : Edges) {w : ℂ} (hw : w^2+w+1=0) :
    (w*T e).re^2 ≤ 3/2 * z₁ e*z₂ e*z₃ e := by
  rw [triangle_re]
  refine (N_re _).trans ((cauchy_two _ _ _ _).trans ?_)
  have hr : (w^2).re = -1/2 := by
    rw [(primitive hw).2.2,Complex.star_def,Complex.conj_re,(primitive hw).1]
  have hc : N (leftCoeff e w)+N (rightCoeff e w) ≤ 3/2 * z₁ e*z₂ e := by
    rw [triangle_coeff,root_norm hw,hr]
    have h := mul_le_mul (opposite_mul e.p e.a) (opposite_mul e.q e.b)
      (by positivity) (by unfold N; positivity)
    have ht := (abs_le.mp (Complex.abs_re_le_norm (e.p * star e.q * e.b * star e.a))).1
    simp only [norm_mul,norm_star] at ht
    unfold z₁ z₂
    linarith only [ht,h]
  unfold z₃
  rw [mul_comm (3/2 * z₁ e*z₂ e)]
  exact mul_le_mul_of_nonneg_left hc (add_nonneg (N_nonneg _) (N_nonneg _))

end Quartet
end Lieb
