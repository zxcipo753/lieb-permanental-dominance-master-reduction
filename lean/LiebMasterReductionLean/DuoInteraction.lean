module

public import LiebMasterReductionLean.DuoAxes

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

def normal (x : Index b) := (Z.basis x).matrix (Z.basis x).f
def clipped (s : Index b → ℝ) (x : Index b) := (Z.basis x).matrix ((Z.basis x).G (s x))

def T (s : Index b → ℝ) (x : Index b) : Square d :=
  if s x ≤ 0.1 then (s x:ℂ) • Z.clipped s x else (k (s x):ℂ) • Z.normal x

theorem d13 (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) (e : x ≠ y)
    (hx : s x ≤ 0.1) : 8.5 * w A x y ^ 2 ≤ (Z.clipped s x * Z.normal y).trace.re := by
  rw [clipped,normal,Spectrum.trace_overlap]
  exact Spectrum.one_small _ _ (h.nonneg x) hx (w_nn A x y)
    (small_cap hp hu h e hx).2 (Z.dot x y)

theorem clipped_both (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) (e : x ≠ y)
    (hx : s x ≤ 0.1) (hy : s y ≤ 0.1) :
    4.8 * w A x y ^ 2 ≤ (Z.clipped s x * Z.clipped s y).trace.re := by
  rw [clipped,clipped,Spectrum.trace_overlap]
  exact Spectrum.two_small _ _ (h.nonneg x) hx (h.nonneg y) hy (w_nn A x y)
    (small_cap hp hu h e hx).2 (Z.dot x y)

theorem scaled_trace (M N : Square d) (a b : ℝ) :
    (((a:ℂ) • M) * ((b:ℂ) • N)).trace.re = a*b*(M*N).trace.re := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem psi_le (A : Pack 4 b) (x y : Index b) : psi A x y ≤ w A x y ^ 2 := by
  unfold psi
  split
  · exact sq_nonneg _
  exact div_le_self (sq_nonneg _) (one_le_rpow
    (le_trans (le_add_of_nonneg_right (by positivity)) (D_ge _ _ _)) (by norm_num))

theorem incident (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) (e : x ≠ y)
    (hx : s x ≤ 0.1) :
    8*s x * (psi A x y * k (s y)) ≤ (Z.T s x * Z.T s y).trace.re := by
  have h₀ : 0 ≤ s x := h.nonneg x
  have h₁ : 0 ≤ s y := h.nonneg y
  rw [T,T,ite_eq_left hx]
  split
  next hy =>
    rw [scaled_trace,k_small hy]
    have ht := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (psi_le A x y) (by norm_num : (0:ℝ) ≤ 4.8)).trans (Z.clipped_both hp hu h e hx hy))
      (mul_nonneg h₀ h₁)
    linarith only [ht]
  rw [scaled_trace]
  have ht := Z.d13 hp hu h e hx
  have hh : 8*psi A x y ≤ (Z.clipped s x * Z.normal y).trace.re := by
    linarith only [ht,psi_le A x y,sq_nonneg (w A x y)]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg h₀ (k_nonneg h₁))]

end Axes
end Duo
end Lieb
