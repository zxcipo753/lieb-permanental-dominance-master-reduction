module

public import LiebMasterReductionLean.CovarianceFactor

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace PairCov
open Real Tilt Panels PairAxes
variable {d : ℕ}

open _root_.Lieb.Affine
namespace Trial
variable (P : Trial d) (a : Spectrum d) (b : Fin d → ℝ)

def logSite := expected (fun z => log (site a b (P.point z)))

theorem affine_transfer (hb : ∀ i, 0 ≤ b i) (ht : ∑ i, b i < 1)
    (H : Square d) (he : H * Hᴴ = P.extra a b) :
    Mean (fun z => log (site a b (P.point z))) (after (fun j i => H i j) b) := by
  let v : Fin d → Fin d → ℂ := fun j i => H i j
  have hc : Continuous (fun z => log (shifted v b z)) := by
    have hc' : Continuous (shifted v b) :=
      ((Q_cont b).comp (dilate b).continuous_of_finiteDimensional).add (Y_cont v)
    apply hc'.log
    intro z
    exact (add_pos_of_pos_of_nonneg ((sub_pos.mpr ht).trans_le (Q_lower hb (dilate b z)))
      (Y_nn v z)).ne'
  refine mean_swap (shift_mean v hb ht) hc (P.cross a b) (1 - ∑ i, b i) ?_ ?_
  · intro z
    rw [shifted,self_eq hb,cross_left,← he,quad_add,quad_Y,add_assoc]
  exact fun z => congrArg log (P.cross_right a b hb z)

theorem small_pair_gain {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1)
    (hp : (P.T - a.matrix (a.small s)).PosSemidef)
    (hv : 4.7*s^4 ≤ (a.matrix (a.small s) * (P.T - a.matrix (a.small s))).trace.re) :
    PairScale.B s ≤ P.logSite a (a.small s) - P.charge (a.matrix (a.small s)) := by
  obtain ⟨N,hn⟩ := gram_factor (P.extra_psd a _ hp)
  have he : Nᴴ * Nᴴᴴ = P.extra a (a.small s) := by rwa [conjTranspose_conjTranspose]
  let v := fun j i => Nᴴ i j
  have hx : size v = (a.matrix (a.small s) * (P.T - a.matrix (a.small s))).trace.re := by
    rw [← P.extra_trace a _ (a.small_nn hs),← he,Axis.trace_norm,Finset.sum_comm]
    rfl
  have hu : ∑ i, a.small s i < 1 := (a.small_sum hs).trans_lt (by linarith)
  have ht' := P.affine_transfer a _ (a.small_nn hs) hu _ he
  have h : P.logSite a (a.small s) = after v (a.small s) := ht'.value
  rw [h]
  exact P.gain_of_form a hs ht hp hv v hx

end Trial
end PairCov
end Lieb
