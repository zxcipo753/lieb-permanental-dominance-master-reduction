module

public import LiebMasterReductionLean.Wick

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Marginal

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

def move (σ : Perm K) : Perm (K → I) := σ.arrowCongr (Equiv.refl I)

def sym (f : (K → I) → ℂ) (x : K → I) := ∑ σ : Perm K, f (move σ x)

omit [Fintype I] in
theorem sym_invariant (f : (K → I) → ℂ) (x : K → I) (σ : Perm K) :
    sym f (move σ x) = sym f x := by
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun g : Perm K => f (move g x))

def moment (f : (K → I) → ℂ) (w : (K → I) → ℝ) : ℂ :=
  ∑ x, (w x : ℂ) * (f x * star (sym f x))

theorem moment_nonneg (f : (K → I) → ℂ) {w : (K → I) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ σ : Perm K, ∀ x, w (move σ x) = w x) :
    0 ≤ (moment f w).re := by
  have he (σ : Perm K) : moment f w =
      ∑ x, (w x : ℂ) * (f (move σ x) * star (sym f x)) := by
    rw [moment,← Equiv.sum_comp (move σ) (fun x => (w x : ℂ) * (f x * star (sym f x)))]
    simp_rw [hs,sym_invariant]
  have hp : 0 < (Fintype.card (Perm K) : ℝ) := by positivity
  apply nonneg_of_mul_nonneg_right _ hp
  have ht : 0 ≤ (∑ _ : Perm K, moment f w).re := by
    rw [Finset.sum_congr rfl (fun σ _ => he σ), Finset.sum_comm,Complex.re_sum]
    apply Finset.sum_nonneg
    intro x _
    rw [← Finset.mul_sum,← Finset.sum_mul]
    change 0 ≤ ((w x : ℂ) * (sym f x * star (sym f x))).re
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_re]
    simp
    exact mul_nonneg (hw x) (Complex.normSq_nonneg _)
  simpa [nsmul_eq_mul] using ht

theorem moment_mono (f : (K → I) → ℂ) {w v : (K → I) → ℝ}
    (hw : ∀ σ : Perm K, ∀ x, w (move σ x) = w x)
    (hv : ∀ σ : Perm K, ∀ x, v (move σ x) = v x) (he : ∀ x, w x ≤ v x) :
    (moment f w).re ≤ (moment f v).re := by
  have hs := moment_nonneg f (w:=fun x => v x - w x)
    (fun x => sub_nonneg.mpr (he x)) (fun σ x => by rw [hw,hv])
  simp only [moment,Complex.ofReal_sub,sub_mul, Finset.sum_sub_distrib,Complex.sub_re] at hs
  exact sub_nonneg.mp hs

theorem moment_form (f : (K → I) → ℂ) (w : (K → I) → ℝ) :
    moment f w = ∑ σ : Perm K, ∑ x, (w x : ℂ) * (f x * star (f (x ∘ σ.symm))) := by
  simp only [moment, sym,star_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem moment_scale (f : (K → I) → ℂ) (w : (K → I) → ℝ) (r : ℝ) :
    moment f (fun x => r * w x) = (r : ℂ) * moment f w := by
  simp [moment, Finset.mul_sum, mul_assoc]

end Marginal
end Lieb
