module

public import LiebMasterReductionLean.WeakDiscount

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
set_option maxHeartbeats 850000 in
theorem ratio_poly {s : ℝ} (hs : 0.1 ≤ s) (ht : s ≤ 0.86) :
    0 ≤ 0.09*(1+2*s)*(85/6*s-(1+0.67*s^2)*(1+s^2/10))-2*s^2*(1+s^2/10)^2*(1+0.67*s^2) := by
  have he : 0.09*(1+2*s)*(85/6*s-(1+0.67*s^2)*(1+s^2/10))-2*s^2*(1+s^2/10)^2*(1+0.67*s^2) =
      7497933833125/34782337107968*(s-0.1)^0*(0.86-s)^8 +
        21264214280875/2173896069248*(s-0.1)^1*(0.86-s)^7 +
        557975423801725/8695584276992*(s-0.1)^2*(0.86-s)^6 +
        204710641752615/1086948034624*(s-0.1)^3*(0.86-s)^5 +
        5235552019615155/17391168553984*(s-0.1)^4*(0.86-s)^4 +
        2972581914487779/10869480346240*(s-0.1)^5*(0.86-s)^3 +
        29101918707765769/217389606924800*(s-0.1)^6*(0.86-s)^2 +
        952980578452591/33967126082000*(s-0.1)^7*(0.86-s)^1 +
        7378411527450733/21738960692480000*(s-0.1)^8*(0.86-s)^0 := by ring
  rw [he]
  have := sub_nonneg.mpr hs
  have := sub_nonneg.mpr ht
  positivity

set_option maxHeartbeats 850000 in
theorem clip_poly {s : ℝ} (hs : 0.1 ≤ s) (ht : s ≤ 0.86) :
    0 ≤ 40/3*s-(1+s^2/10)*(1+0.67*s^2)*(1+1.6*s) := by
  have he : 40/3*s-(1+s^2/10)*(1+0.67*s^2)*(1+1.6*s) =
      616475855/950822016*(s-0.1)^0*(0.86-s)^5 +
        11992408905/316940672*(s-0.1)^1*(0.86-s)^4 +
        67632372719/475411008*(s-0.1)^2*(0.86-s)^3 +
        485014503827/2377055040*(s-0.1)^3*(0.86-s)^2 +
        1024108449097/7923516800*(s-0.1)^4*(0.86-s)^1 +
        17930799261703/594263760000*(s-0.1)^5*(0.86-s)^0 := by ring
  rw [he]
  have := sub_nonneg.mpr hs
  have := sub_nonneg.mpr ht
  positivity

set_option maxHeartbeats 850000 in
theorem small_poly {s : ℝ} (hs : 0.1 ≤ s) (ht : s ≤ 0.5) :
    0 ≤ 1.2*(1+(0.35+2.5*s)*s*(1+s))-(0.35+2.5*s)*(1+s) := by
  have he : 1.2*(1+(0.35+2.5*s)*s*(1+s))-(0.35+2.5*s)*(1+s) =
      387/40*(s-0.1)^0*(0.5-s)^3 +
        311/20*(s-0.1)^1*(0.5-s)^2 +
        53/8*(s-0.1)^2*(0.5-s)^1 +
        15/4*(s-0.1)^3*(0.5-s)^0 := by ring
  rw [he]
  have := sub_nonneg.mpr hs
  have := sub_nonneg.mpr ht
  positivity


theorem k_twice {s : ℝ} (hs : 0.1 ≤ s) (ht : s ≤ 0.86) : k s ≤ 2*s := by
  rcases le_total s 0.5 with h|h
  · rw [k_second hs h]
    nlinarith
  rcases le_total s 0.75 with h'|h'
  · rw [k_third h h']; linarith
  rcases le_total s 0.85 with h''|h''
  · rw [k_fourth h' h'']; linarith
  linarith [k_le s]

theorem k_ratio {s : ℝ} (hs : 0.1 ≤ s) (ht : s ≤ 0.86) :
    k s*(1+s)/2 ≤ 0.6*s*(1+k s*(1+s)) := by
  rcases le_total s 0.5 with h|h
  · rw [k_second hs h]
    linarith only [mul_nonneg (by linarith : 0 ≤ s) (small_poly hs h)]
  rcases le_total s 0.75 with h'|h'
  · rw [k_third h h']
    linarith only [mul_nonneg (by linarith : 0 ≤ s) (by nlinarith :
      0 ≤ 1.2*(1+1.6*s*(1+s))-1.6*(1+s))]
  have hv := k_nonneg (show 0 ≤ s by linarith)
  have hu := k_twice hs ht
  linarith only [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ k s*(1+s)),
    mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1+s),
    show 0 ≤ s*(0.5-0.1*s) by apply mul_nonneg <;> linarith,
    show 0 ≤ s by linarith]

end WeakAxis
end Lieb
