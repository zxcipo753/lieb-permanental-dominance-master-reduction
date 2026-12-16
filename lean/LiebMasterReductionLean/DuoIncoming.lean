module

public import LiebMasterReductionLean.DuoInteraction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

open PairAxes
variable {d : ℕ}

variable {s : Index b → ℝ} {x y : Index b}

namespace Axes
open PairScale
variable (Z : Axes A d)

def total (s : Index b → ℝ) := ∑ x, Z.T s x

def incoming (s : Index b → ℝ) (x : Index b) :=
  (Z.T s x * (Z.total s - Z.T s x)).trace.re

theorem incoming_sum (s : Index b → ℝ) (x : Index b) :
    Z.incoming s x = ∑ y ∈ Finset.univ.erase x, (Z.T s x * Z.T s y).trace.re := by
  rw [incoming,total,← Finset.sum_erase_eq_sub (Finset.mem_univ x),Matrix.mul_sum,
    Matrix.trace_sum,Complex.re_sum]

theorem d14 (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) (hx : s x ≤ 0.1) :
    4.8 * s x ^ 2 * phi (s x) ≤ Z.incoming s x := by
  have he := h.fixed x
  change k (s x) * phi (s x) = ∑ j, psi A x j * k (s j) at he
  rw [k_small hx,← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    show psi A x x = 0 by simp [psi],zero_mul,add_zero] at he
  rw [incoming_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun j hj => Z.incident hp hu h
    (Ne.symm (Finset.mem_erase.mp hj).1) hx)
  rw [← Finset.mul_sum,← he]
  exact le_of_eq (by ring)

theorem small_floor {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 0.1) :
    4.7 * z ^ 4 ≤ 4.8 * z ^ 2 * phi z := by
  have hd : (1+2*z^2)^(1/3:ℝ) ≤ 4.8/4.7 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ (0:ℕ))).mp
    rw [root_cube (by positivity)]
    linarith only [pow_le_pow_left₀ hz hs 2]
  rw [phi,min_eq_left (by linarith : z ≤ 1),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (pow_nonneg hz 4)]

theorem small_incoming (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) (hx : s x ≤ 0.1) :
    4.7 * s x ^ 4 ≤ Z.incoming s x :=
  (small_floor (h.nonneg _) hx).trans (Z.d14 hp hu h hx)

end Axes
end Duo
end Lieb
