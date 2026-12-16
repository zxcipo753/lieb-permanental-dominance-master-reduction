module

public import LiebMasterReductionLean.AffineLoss
public import LiebMasterReductionLean.DuoIncoming

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {a : I → ℝ}

theorem loss [DecidableEq I] {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1)
    (ha : ∀ i, 0 ≤ a i) (he : energy a ≤ s^2) (hr : ∑ i, a i ≤ 1.415*s) :
    (∑ i, (a i - log (1+a i))) - baseLog a ≤ 1.18*s^4 := by
  have hu : ∑ i, a i < 1 := by linarith
  exact (shortfall ha hu).trans ((mul_le_mul_of_nonneg_left (mass_error (by nlinarith : energy a < 1))
      (inv_nonneg.mpr (sub_nonneg.mpr hu.le))).trans
    (scalar_bound hs ht (Finset.sum_nonneg fun _ _ => sq_nonneg _) he hr))

end Affine

namespace PairAxes
open Real
variable {d : ℕ}

namespace Spectrum
variable (a c : Spectrum d)

variable {s t : ℝ}

def small (s : ℝ) (i : Fin d) := s * a.G s i

theorem f_sum : ∑ i, a.f i ≤ 1.415 := by
  let u := Finset.univ.filter fun i => a.f i ≠ 0
  have hf : ∑ i ∈ u, a.f i = ∑ i, a.f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hn
    simpa [u] using hn
  have hh := Finset.sum_mul_sq_le_sq_mul_sq u (fun _ => (1:ℝ)) a.f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hf] at hh
  have hn : (u.card:ℝ) ≤ 2 := by exact_mod_cast a.support
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg (show u ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ => sq_nonneg (a.f i))
  rw [a.unit] at h₁
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [hh,mul_le_mul hn h₁ (Finset.sum_nonneg fun i _ => sq_nonneg (a.f i)) (by norm_num)]

theorem small_nn (hs : 0 ≤ s) (i : Fin d) : 0 ≤ a.small s i :=
  mul_nonneg hs (a.G_nn s i)

theorem small_sum (hs : 0 ≤ s) : ∑ i, a.small s i ≤ 1.415*s := by
  unfold small
  rw [← Finset.mul_sum,mul_comm 1.415]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => a.G_le s i).trans a.f_sum) hs

theorem small_energy (s : ℝ) : Affine.energy (a.small s) ≤ s^2 := by
  simp only [Affine.energy,small,mul_pow,← Finset.mul_sum]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [← a.unit]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (a.G_nn s i) (a.G_le s i) 2

theorem d15 (hs : 0 ≤ s) (ht : s ≤ 0.1) :
    (∑ i, (a.small s i - log (1+a.small s i))) - Affine.baseLog (a.small s) ≤ 1.18*s^4 :=
  Affine.loss hs ht (a.small_nn hs) (a.small_energy _) (a.small_sum hs)

end Spectrum
end PairAxes
end Lieb
