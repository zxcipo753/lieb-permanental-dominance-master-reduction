module

public import LiebMasterReductionLean.LowGradient

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]

def minorForm (Y : ArrayM d n) (i : Fin (n+1)) := Y.submatrix id i.succAbove

theorem grad_integrand (Y : ArrayM d n) (v z : Fin d → ℂ) :
    (↑(‖grad Y v z‖^2 * gaussian z) : ℂ) =
      ∑ i, ∑ j, (Yᴴ *ᵥ v) i * star ((Yᴴ *ᵥ v) j) *
        mixed (minorForm Y i) (minorForm Y j) z := by
  rw [Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    ← Complex.star_def,gradient_cut,star_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul,mixed,minorForm,minorForm]
  ring

theorem density_expand (Y : ArrayM d n) (v : Fin d → ℂ) :
    star v ⬝ᵥ (Marginal.density Y *ᵥ v) =
      ∑ i, ∑ j, (Yᴴ *ᵥ v) i * star ((Yᴴ *ᵥ v) j) * omitted (Yᴴ*Y) i j := by
  rw [Marginal.density,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← star_star (star v ᵥ* Y),star_vecMul,star_star]
  generalize Yᴴ *ᵥ v = w
  simp only [mulVec,dotProduct,transpose_apply,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem grad_mean (Y : ArrayM d n) (v : Fin d → ℂ) :
    Mean (fun z => ‖grad Y v z‖^2) (quad (Marginal.density Y) v) := by
  have hi (i j) := (mixed_wick (minorForm Y i) (minorForm Y j)).1.const_mul
    ((Yᴴ *ᵥ v) i * star ((Yᴴ *ᵥ v) j))
  have hj (i) := integrable_finsetSum Finset.univ fun j _ => hi i j
  have h : Integrable (fun z => (↑(‖grad Y v z‖^2 * gaussian z) : ℂ)) := by
    simp_rw [grad_integrand]
    exact integrable_finsetSum Finset.univ fun i _ => hj i
  refine ⟨h.re,?_⟩
  suffices (↑(∫ z, ‖grad Y v z‖^2 * gaussian z) : ℂ) = star v ⬝ᵥ (Marginal.density Y *ᵥ v)
    from congrArg Complex.re this
  rw [← integral_complex_ofReal,density_expand]
  simp_rw [grad_integrand]
  rw [integral_finsetSum _ fun i _ => hj i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,minorForm,minorForm,mixed_minor]

end Low
end Lieb
