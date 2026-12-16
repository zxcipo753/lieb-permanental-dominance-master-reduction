module

public import LiebMasterReductionLean.LogIncrement

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Affine
open Tilt Real MeasureTheory Set
variable {I : Type} [Fintype I]

variable {a : I → ℝ}

theorem net_bound {s x : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1) (hx : 4.7*s^4 ≤ x) :
    min (x/2) (1.415*s) + 1.68*s^4 ≤ x / (1.12+2*x) := by
  have hn := (show 0 ≤ 4.7*s^4 by positivity).trans hx
  have hm : s^4 ≤ 0.0001 := by linarith only [pow_le_pow_left₀ hs ht 4]
  rw [le_div_iff₀ (by positivity)]
  by_cases he : x ≤ 0.001
  · refine le_trans (mul_le_mul_of_nonneg_right (add_le_add (min_le_left _ _) le_rfl)
      (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (by linarith : 1.12+2*x ≤ 1.122) (by positivity)) ?_
    linarith only [hx,hn]
  by_cases hf : x ≤ 0.3
  · have hu : min (x/2) (1.415*s) + 1.68*s^4 ≤ x/2 + 0.00039 :=
      add_le_add (min_le_left _ _) (by linarith)
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1.12+2*x)).trans ?_
    linarith only [mul_nonneg (show 0 ≤ x-0.001 by linarith) (sub_nonneg.mpr hf),he]
  have hu : min (x/2) (1.415*s) + 1.68*s^4 ≤ 0.17 := by
    linarith only [min_le_right (x/2) (1.415*s),hm,ht]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1.12+2*x)).trans ?_
  linarith

theorem B_small {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1) :
    PairScale.B s ≤ s^4/2 := by
  have he := pow_le_pow_left₀ (PairScale.phi_nn hs)
    (Duo.small_phi (by linarith : s ≤ 1)) 2
  rw [PairScale.B]
  linarith only [he,Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + PairScale.phi s ^ 2)]

theorem small_net [DecidableEq I] {K : Type} [Fintype K] (v : K → I → ℂ)
    {s c : ℝ} (hs : 0 ≤ s) (ht : s ≤ 0.1)
    (ha : ∀ i, 0 ≤ a i) (he : energy a ≤ s^2) (hr : ∑ i, a i ≤ 1.415*s)
    (hx : 4.7*s^4 ≤ size v)
    (hc : c - (∑ i, (a i - log (1+a i))) ≤ min (size v / 2) (1.415*s)) :
    PairScale.B s ≤ after v a - c := by
  have hu : ∑ i, a i < 1 := by linarith
  linarith only [B_small hs ht,hc,net_bound hs ht hx,loss hs ht ha he hr,
    improvement v hs ht ha he hu]

end Affine
end Lieb
