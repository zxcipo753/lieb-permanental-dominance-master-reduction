module

public import LiebMasterReductionLean.PanelLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels

open Real

/- The bounds in the six rows of the quintic interval table. The
polynomials are expressed in nonnegative powers of distances to the two
endpoints. Each displayed margin is retained. -/
set_option maxHeartbeats 1500000 in
theorem panel1 {w : ℝ} (hw : 0 < w) (hl : 0/60 ≤ w) (hh : w ≤ 10/60) :
    684/10000 ≤ lower w := by
  have hm : 20149/10000 ≤ -log (8/60) := by
    apply log_cut (61024338/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 12044/10000 ≤ -log (target (8/60)) := by
    apply log_cut (36939030/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (8/60) (20149/10000) (12044/10000) w - 684/10000 =
      (989962486128/18975625) * (w-0/60)^0 * (10/60-w)^7 +
      (2001174499944/3795125) * (w-0/60)^1 * (10/60-w)^6 +
      (35003174332644/18975625) * (w-0/60)^2 * (10/60-w)^5 +
      (2393235806076/759025) * (w-0/60)^3 * (10/60-w)^4 +
      (10935443673216/3795125) * (w-0/60)^4 * (10/60-w)^3 +
      (25785029704668/18975625) * (w-0/60)^5 * (10/60-w)^2 +
      (198058661946/759025) * (w-0/60)^6 * (10/60-w)^1 +
      (16786964/18975625) * (w-0/60)^7 * (10/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [← sub_nonneg,he]
  positivity

set_option maxHeartbeats 1500000 in
theorem panel2 {w : ℝ} (hw : 0 < w) (hl : 10/60 ≤ w) (hh : w ≤ 16/60) :
    361/10000 ≤ lower w := by
  have hm : 15293/10000 ≤ -log (13/60) := by
    apply log_cut (46669465/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 14473/10000 ≤ -log (target (13/60)) := by
    apply log_cut (44220674/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (13/60) (15293/10000) (14473/10000) w - 361/10000 =
      (30583098779395000/173329051311) * (w-10/60)^0 * (16/60-w)^7 +
      (550068034190264350/173329051311) * (w-10/60)^1 * (16/60-w)^6 +
      (759822649052100880/57776350437) * (w-10/60)^2 * (16/60-w)^5 +
      (4231928818548331700/173329051311) * (w-10/60)^3 * (16/60-w)^4 +
      (4060866997730324150/173329051311) * (w-10/60)^4 * (16/60-w)^3 +
      (659029004068965070/57776350437) * (w-10/60)^5 * (16/60-w)^2 +
      (388271283110151796/173329051311) * (w-10/60)^6 * (16/60-w)^1 +
      (526962495309008/866645256555) * (w-10/60)^7 * (16/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [← sub_nonneg,he]
  positivity

set_option maxHeartbeats 1500000 in
theorem panel3 {w : ℝ} (hw : 0 < w) (hl : 16/60 ≤ w) (hh : w ≤ 24/60) :
    389/10000 ≤ lower w := by
  have hm : 10986/10000 ≤ -log (20/60) := by
    apply log_cut (33748990/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 15612/10000 ≤ -log (target (20/60)) := by
    apply log_cut (47617576/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (20/60) (10986/10000) (15612/10000) w - 389/10000 =
      (9047489/174080) * (w-16/60)^0 * (24/60-w)^7 +
      (67925860167/174080) * (w-16/60)^1 * (24/60-w)^6 +
      (339640447029/174080) * (w-16/60)^2 * (24/60-w)^5 +
      (136698292647/34816) * (w-16/60)^3 * (24/60-w)^4 +
      (138920617863/34816) * (w-16/60)^4 * (24/60-w)^3 +
      (360649397781/174080) * (w-16/60)^5 * (24/60-w)^2 +
      (80741410983/174080) * (w-16/60)^6 * (24/60-w)^1 +
      (2927204001/174080) * (w-16/60)^7 * (24/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [← sub_nonneg,he]
  positivity

set_option maxHeartbeats 1500000 in
theorem panel4 {w : ℝ} (hw : 0 < w) (hl : 24/60 ≤ w) (hh : w ≤ 33/60) :
    33/10000 ≤ lower w := by
  have hm : 7270/10000 ≤ -log (29/60) := by
    apply log_cut (22464111/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 13121/10000 ≤ -log (target (29/60)) := by
    apply log_cut (40175345/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (29/60) (7270/10000) (13121/10000) w - 33/10000 =
      (158950753327040512/6639171329745) * (w-24/60)^0 * (33/60-w)^7 +
      (1846763002577598208/6639171329745) * (w-24/60)^1 * (33/60-w)^6 +
      (2284659830566597696/2213057109915) * (w-24/60)^2 * (33/60-w)^5 +
      (2428464829531298752/1327834265949) * (w-24/60)^3 * (33/60-w)^4 +
      (78521077259824256/45787388481) * (w-24/60)^4 * (33/60-w)^3 +
      (1826809844169796288/2213057109915) * (w-24/60)^5 * (33/60-w)^2 +
      (1071398267068158856/6639171329745) * (w-24/60)^6 * (33/60-w)^1 +
      (365376357496846/6639171329745) * (w-24/60)^7 * (33/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [← sub_nonneg,he]
  positivity

set_option maxHeartbeats 1500000 in
theorem panel5 {w : ℝ} (hw : 0 < w) (hl : 33/60 ≤ w) (hh : w ≤ 38/60) :
    58/10000 ≤ lower w := by
  have hm : 5108/10000 ≤ -log (36/60) := by
    apply log_cut (15836562/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 9867/10000 ≤ -log (target (36/60)) := by
    apply log_cut (30364244/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (36/60) (5108/10000) (9867/10000) w - 58/10000 =
      (72626836229208/91015625) * (w-33/60)^0 * (38/60-w)^7 +
      (614738827446966/91015625) * (w-33/60)^1 * (38/60-w)^6 +
      (1988782263829728/91015625) * (w-33/60)^2 * (38/60-w)^5 +
      (652216429840536/18203125) * (w-33/60)^3 * (38/60-w)^4 +
      (581757693996096/18203125) * (w-33/60)^4 * (38/60-w)^3 +
      (1351793677212768/91015625) * (w-33/60)^5 * (38/60-w)^2 +
      (257681623286016/91015625) * (w-33/60)^6 * (38/60-w)^1 +
      (264503056768/91015625) * (w-33/60)^7 * (38/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [← sub_nonneg,he]
  positivity

set_option maxHeartbeats 1500000 in
theorem panel6 {w : ℝ} (hw : 0 < w) (hl : 38/60 ≤ w) (hh : w ≤ 40/60) :
    17/10000 ≤ lower w := by
  have hm : 4307/10000 ≤ -log (39/60) := by
    apply log_cut (13371759/1000000000) <;> norm_num [Finset.sum_range_succ]
  have hn : 8439/10000 ≤ -log (target (39/60)) := by
    apply log_cut (26029085/1000000000) <;> norm_num [target, Finset.sum_range_succ]
  refine le_trans ?_ (lower_tangent hw (by norm_num) hm hn)
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hh
  have he : tangent (39/60) (4307/10000) (8439/10000) w - 17/10000 =
      (741609941921272/2981355) * (w-38/60)^0 * (40/60-w)^7 +
      (997502184512486/596271) * (w-38/60)^1 * (40/60-w)^6 +
      (921728310195560/198757) * (w-38/60)^2 * (40/60-w)^5 +
      (4053473182472900/596271) * (w-38/60)^3 * (40/60-w)^4 +
      (3320774477730950/596271) * (w-38/60)^4 * (40/60-w)^3 +
      (481854177358630/198757) * (w-38/60)^5 * (40/60-w)^2 +
      (263528850935900/596271) * (w-38/60)^6 * (40/60-w)^1 +
      (1272348338000/596271) * (w-38/60)^7 * (40/60-w)^0 := by
    unfold tangent shape target correction
    ring
  rw [← sub_nonneg,he]
  positivity

theorem lower_nonneg {w : ℝ} (hw : 0 < w) (hu : w ≤ 2/3) : 0 ≤ lower w := by
  by_cases h0 : w ≤ 10/60
  · exact le_trans (by norm_num) (panel1 hw (by linarith) h0)
  by_cases h1 : w ≤ 16/60
  · exact le_trans (by norm_num) (panel2 hw (by linarith) h1)
  by_cases h2 : w ≤ 24/60
  · exact le_trans (by norm_num) (panel3 hw (by linarith) h2)
  by_cases h3 : w ≤ 33/60
  · exact le_trans (by norm_num) (panel4 hw (by linarith) h3)
  by_cases h4 : w ≤ 38/60
  · exact le_trans (by norm_num) (panel5 hw (by linarith) h4)
  exact le_trans (by norm_num) (panel6 hw (by linarith) (by linarith))

end Panels
end Lieb
