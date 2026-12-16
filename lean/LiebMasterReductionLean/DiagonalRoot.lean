module

public import LiebMasterReductionLean.CovarianceSwap

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

open MeasureTheory _root_.Lieb.Affine

variable {b : Fin d → ℝ}

def root (b : Fin d → ℝ) := diagReal (fun i => √(b i))

theorem root_star (b : Fin d → ℝ) : (root b)ᴴ = root b := by
  ext i j
  by_cases h : i=j
  · subst j; simp [root,diagReal]
  simp [root,diagReal,h,Ne.symm h]

theorem root_sq (hb : ∀ i, 0 ≤ b i) : root b * root b = diagReal b := by
  rw [root,diagReal,diagonal_mul_diagonal,diagReal]
  exact congrArg diagonal (funext fun i => by rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hb i)])

def plus (b : Fin d → ℝ) := root (fun i => 1+b i)

theorem plus_sq (hb : ∀ i, 0 ≤ b i) : plus b * (plus b)ᴴ = 1 + diagReal b := by
  rw [plus,root_star,root_sq (fun i => add_nonneg zero_le_one (hb i))]
  ext i j
  by_cases h : i = j <;> simp [h,diagReal]

theorem dilate_eq (b : Fin d → ℝ) (z : Fin d → ℂ) : plus b *ᵥ z = dilate b z := by
  funext i
  exact Matrix.mulVec_diagonal _ _ _

theorem Q_eq (b : Fin d → ℝ) (z : Fin d → ℂ) :
    Q b z = (1-∑ i, b i) + quad (diagReal b) z := by
  simp only [Q,Lieb.Affine.delta,diag_quad,mul_sub,mul_one,Finset.sum_sub_distrib]
  ring

theorem self_eq (hb : ∀ i, 0 ≤ b i) (z : Fin d → ℂ) :
    Q b (dilate b z) = (1-∑ i, b i) + quad (root b * (1+diagReal b) * root b) z := by
  rw [Q_eq,← dilate_eq,adjoint_form]
  congr 2
  rw [← plus_sq hb,← root_sq hb,plus,root_star]
  simp only [root,diagReal,diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => by ring)

end PairCov
end Lieb
