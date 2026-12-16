module

public import LiebMasterReductionLean.PairTrialBasis

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

namespace Trial
variable (P : Trial d) (a : Spectrum d) (b : Fin d → ℝ)

theorem local_cost (hb : ∀ i, 0 ≤ b i) (hp : (P.T - a.matrix b).PosSemidef) :
    P.charge (a.matrix b) - (∑ i, (b i - log (1+b i))) ≤
      min ((a.matrix b * (P.T - a.matrix b)).trace.re/2) (∑ i, b i) := by
  let e := fun i => ∑ j, P.weights a i j * P.t j
  let u := fun i => (∑ j, P.weights a i j * J (P.t j)) - J (b i)
  have hu (i) : u i ≤ min ((e i - b i)/2) 1 :=
    increment (fun j => Spectrum.entries_nonneg _ _ i j) P.nn
      (a.rows (P.align a) i) (hb i) (P.dominates a b hp i)
  have he : (a.matrix b * (P.T - a.matrix b)).trace.re = ∑ i, b i * (e i - b i) := by
    rw [trace_local,rotate_sub,rotate_self]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.sub_apply,Complex.sub_re,T,
      rotate_entry,diagReal,diagonal_apply_eq,Complex.ofReal_re]
  rw [charge,overlap,← Tilt.cost_formula,← Finset.sum_sub_distrib,he,Finset.sum_div]
  simp only [Function.comp_apply,← mul_sub]
  apply le_min
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hu i).trans (min_le_left _ _)) (hb i)
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hb i)
    ((hu i).trans (min_le_right _ _))

theorem gain_of_form {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1)
    (hp : (P.T - a.matrix (a.small s)).PosSemidef)
    (hv : 4.7*s^4 ≤ (a.matrix (a.small s) * (P.T - a.matrix (a.small s))).trace.re)
    (v : Fin d → Fin d → ℂ)
    (he : Affine.size v = (a.matrix (a.small s) * (P.T - a.matrix (a.small s))).trace.re) :
    PairScale.B s ≤ Affine.after v (a.small s) - P.charge (a.matrix (a.small s)) := by
  apply Affine.small_net v hs ht (a.small_nn hs) (a.small_energy s)
    (a.small_sum hs) (hv.trans_eq he.symm)
  rw [he]
  exact (P.local_cost a _ (a.small_nn hs) hp).trans (min_le_min le_rfl (a.small_sum hs))

end Trial
end PairCov
end Lieb
