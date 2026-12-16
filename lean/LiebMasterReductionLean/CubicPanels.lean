module

public import LiebMasterReductionLean.Gain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Cubic
open Real Balance Panels

def target (w : ℝ) := w^2+(1-w)^4
def lower (w : ℝ) :=
  (4*shape w+6*w)*(-log w) + shape w*(-log (target w)) - 6*(1-w)
    + 6*shape w*(correction w-578/1000)

def tangent (c m n w : ℝ) :=
  (4*shape w+6*w)*(m+1-w/c) + shape w*(n+1-target w/target c) - 6*(1-w)
    + 6*shape w*(correction w-578/1000)

theorem target_pos {w : ℝ} (hw : 0 < w) : 0 < target w := by
  unfold target
  positivity

theorem lower_tangent {w c m n : ℝ} (hw : 0 < w) (hc : 0 < c)
    (hm : m ≤ -log c) (hn : n ≤ -log (target c)) : tangent c m n w ≤ lower w := by
  have hs := shape_pos w
  have h₁ : m+1-w/c ≤ -log w := by linarith only [hm,Reveal.log_tangent hw hc]
  have h₂ : n+1-target w/target c ≤ -log (target w) := by
    linarith only [hn,Reveal.log_tangent (target_pos hw) (target_pos hc)]
  unfold tangent lower
  exact add_le_add (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ hs.le)) le_rfl) le_rfl

set_option maxHeartbeats 1500000 in
theorem part1 {w : ℝ} (hw : 0 < w) (hl : 0/60 ≤ w) (hh : w ≤ 10/60) :
    0 ≤ lower w := by
  have hm : 201490/100000 ≤ -log (8/60) := by
    apply log_cut (61024338/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 54137/100000 ≤ -log (target (8/60)) := by
    apply log_cut (16775760/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (8/60) (201490/100000) (54137/100000) w =
      (62230148237916/92065625) * (w-0/60)^0 * (10/60-w)^7 +
      (403602890686146/92065625) * (w-0/60)^1 * (10/60-w)^6 +
      (1098685370049471/92065625) * (w-0/60)^2 * (10/60-w)^5 +
      (64667840057289/3682625) * (w-0/60)^3 * (10/60-w)^4 +
      (54942505619202/3682625) * (w-0/60)^4 * (10/60-w)^3 +
      (660185168353056/92065625) * (w-0/60)^5 * (10/60-w)^2 +
      (159045259416471/92065625) * (w-0/60)^6 * (10/60-w)^1 +
      (13039302473106/92065625) * (w-0/60)^7 * (10/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
theorem part2 {w : ℝ} (hw : 0 < w) (hl : 10/60 ≤ w) (hh : w ≤ 16/60) :
    0 ≤ lower w := by
  have hm : 152939/100000 ≤ -log (13/60) := by
    apply log_cut (46669465/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 85928/100000 ≤ -log (target (13/60)) := by
    apply log_cut (26495452/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (13/60) (152939/100000) (85928/100000) w =
      (247661782467689225/52010543637) * (w-10/60)^0 * (16/60-w)^7 +
      (1636447325051681810/52010543637) * (w-10/60)^1 * (16/60-w)^6 +
      (1500382829953395956/17336847879) * (w-10/60)^2 * (16/60-w)^5 +
      (6627514203424664440/52010543637) * (w-10/60)^3 * (16/60-w)^4 +
      (5558472052911723280/52010543637) * (w-10/60)^4 * (16/60-w)^3 +
      (858685300762881620/17336847879) * (w-10/60)^5 * (16/60-w)^2 +
      (566060203046360948/52010543637) * (w-10/60)^6 * (16/60-w)^1 +
      (166625331573220144/260052718185) * (w-10/60)^7 * (16/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
theorem part3 {w : ℝ} (hw : 0 < w) (hl : 16/60 ≤ w) (hh : w ≤ 22/60) :
    0 ≤ lower w := by
  have hm : 114990/100000 ≤ -log (19/60) := by
    apply log_cut (35296568/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 114471/100000 ≤ -log (target (19/60)) := by
    apply log_cut (35140049/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (19/60) (114990/100000) (114471/100000) w =
      (319357808725527892/285701876055) * (w-16/60)^0 * (22/60-w)^7 +
      (2611076164680749818/285701876055) * (w-16/60)^1 * (22/60-w)^6 +
      (2794928547688210171/95233958685) * (w-16/60)^2 * (22/60-w)^5 +
      (2789803079105650927/57140375211) * (w-16/60)^3 * (22/60-w)^4 +
      (2597450741483787814/57140375211) * (w-16/60)^4 * (22/60-w)^3 +
      (2218738371519160648/95233958685) * (w-16/60)^5 * (22/60-w)^2 +
      (1653744339556060831/285701876055) * (w-16/60)^6 * (22/60-w)^1 +
      (128834652577546276/285701876055) * (w-16/60)^7 * (22/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
theorem part4 {w : ℝ} (hw : 0 < w) (hl : 22/60 ≤ w) (hh : w ≤ 29/60) :
    0 ≤ lower w := by
  have hm : 87546/100000 ≤ -log (25/60) := by
    apply log_cut (26987546/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 123994/100000 ≤ -log (target (25/60)) := by
    apply log_cut (38007175/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (25/60) (87546/100000) (123994/100000) w =
      (5480406050706816/24710407715) * (w-22/60)^0 * (29/60-w)^7 +
      (7507062293996352/3530058245) * (w-22/60)^1 * (29/60-w)^6 +
      (25871123814476832/3530058245) * (w-22/60)^2 * (29/60-w)^5 +
      (8841471953902608/706011649) * (w-22/60)^3 * (29/60-w)^4 +
      (8165325263682696/706011649) * (w-22/60)^4 * (29/60-w)^3 +
      (19784758239891756/3530058245) * (w-22/60)^5 * (29/60-w)^2 +
      (589327464044742/504294035) * (w-22/60)^6 * (29/60-w)^1 +
      (747425769078693/24710407715) * (w-22/60)^7 * (29/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
theorem part5 {w : ℝ} (hw : 0 < w) (hl : 29/60 ≤ w) (hh : w ≤ 34/60) :
    0 ≤ lower w := by
  have hm : 62860/100000 ≤ -log (32/60) := by
    apply log_cut (19452334/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 110300/100000 ≤ -log (target (32/60)) := by
    apply log_cut (33881684/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (32/60) (62860/100000) (110300/100000) w =
      (11279284328193753/6562890625) * (w-29/60)^0 * (34/60-w)^7 +
      (95873732336621166/6562890625) * (w-29/60)^1 * (34/60-w)^6 +
      (317604156567593508/6562890625) * (w-29/60)^2 * (34/60-w)^5 +
      (108915987790933656/1312578125) * (w-29/60)^3 * (34/60-w)^4 +
      (104978317279595376/1312578125) * (w-29/60)^4 * (34/60-w)^3 +
      (282000897710035488/6562890625) * (w-29/60)^5 * (34/60-w)^2 +
      (75913063005326016/6562890625) * (w-29/60)^6 * (34/60-w)^1 +
      (7233517360030848/6562890625) * (w-29/60)^7 * (34/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
theorem part6 {w : ℝ} (hw : 0 < w) (hl : 34/60 ≤ w) (hh : w ≤ 38/60) :
    0 ≤ lower w := by
  have hm : 51082/100000 ≤ -log (36/60) := by
    apply log_cut (15836562/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 95295/100000 ≤ -log (target (36/60)) := by
    apply log_cut (29340784/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (36/60) (51082/100000) (95295/100000) w =
      (212188231509/38560) * (w-34/60)^0 * (38/60-w)^7 +
      (3238330299777/77120) * (w-34/60)^1 * (38/60-w)^6 +
      (616642139457/4820) * (w-34/60)^2 * (38/60-w)^5 +
      (3120146255103/15424) * (w-34/60)^3 * (38/60-w)^4 +
      (1365239699433/7712) * (w-34/60)^4 * (38/60-w)^3 +
      (6352541002431/77120) * (w-34/60)^5 * (38/60-w)^2 +
      (319696616451/19280) * (w-34/60)^6 * (38/60-w)^1 +
      (30231530469/77120) * (w-34/60)^7 * (38/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1500000 in
theorem part7 {w : ℝ} (hw : 0 < w) (hl : 38/60 ≤ w) (hh : w ≤ 40/60) :
    0 ≤ lower w := by
  have hm : 40546/100000 ≤ -log (40/60) := by
    apply log_cut (12590848/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 78353/100000 ≤ -log (target (40/60)) := by
    apply log_cut (24188016/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (40/60) (40546/100000) (78353/100000) w =
      (14729541036/185) * (w-38/60)^0 * (40/60-w)^7 +
      (27731661243/37) * (w-38/60)^1 * (40/60-w)^6 +
      (95671801260/37) * (w-38/60)^2 * (40/60-w)^5 +
      (165413254170/37) * (w-38/60)^3 * (40/60-w)^4 +
      (156458207085/37) * (w-38/60)^4 * (40/60-w)^3 +
      (79502270967/37) * (w-38/60)^5 * (40/60-w)^2 +
      (18692536350/37) * (w-38/60)^6 * (40/60-w)^1 +
      (30304500) * (w-38/60)^7 * (40/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [he]
  positivity


theorem lower_nonneg {w : ℝ} (hw : 0 < w) (hu : w ≤ 2/3) : 0 ≤ lower w := by
  by_cases h0 : w ≤ 10/60
  · exact part1 hw (by linarith) h0
  by_cases h1 : w ≤ 16/60
  · exact part2 hw (by linarith) h1
  by_cases h2 : w ≤ 22/60
  · exact part3 hw (by linarith) h2
  by_cases h3 : w ≤ 29/60
  · exact part4 hw (by linarith) h3
  by_cases h4 : w ≤ 34/60
  · exact part5 hw (by linarith) h4
  by_cases h5 : w ≤ 38/60
  · exact part6 hw (by linarith) h5
  exact part7 hw (by linarith) (by linarith)

theorem lower_identity {x : ℝ} (hx : 0 ≤ x) :
    let w := 1/(1+x)
    lower w = shape w * (6*(floorLarge x - cost x) - log (1+radius x^2)) := by
  intro w
  have hw : 0 < w := by unfold w; positivity
  have hr := radius_nonneg hx
  have hd : 0 < 1+radius x := by positivity
  have he : shape w = w*(1+radius x) := by
    unfold shape w radius
    field_simp
    ring
  have hq : target w = w^2*(1+radius x^2) := by
    unfold target w radius
    field_simp
    ring
  have ht : w*(1+x) = 1 := one_div_mul_cancel (by positivity)
  have hlog : log w = -log (1+x) := by simp [w]
  rw [lower, hq, Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog, he,
    floorLarge, cost]
  change _ = w * _ * (6*(log (1+x) - _ + correction w - _) - _)
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [ht, congrArg (· * radius x) ht]

theorem large_gain {x : ℝ} (hx : 1/2 ≤ x) :
    log (1+radius x^2) ≤ 6*(floorLarge x - cost x) := by
  have hx0 : 0 ≤ x := by linarith
  have hw : 0 < 1/(1+x) := by positivity
  have hl := lower_nonneg hw ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [lower_identity hx0] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl (shape_pos _))

end Cubic
end Lieb
