module

public import LiebMasterReductionLean.RadialBox

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
set_option maxHeartbeats 1400000 in
theorem panel14 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 4 ≤ s) (hv : s ≤ 5) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=10.5575) (w:=0.11437) (m:=2.3568354) (b:=0.5543304) (r:=0.0213926)
    (c:=0.2957156) (e:=0.1993003) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.07643121 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.5543304) (m:=0.0213926) (t:=7.74327) (l:=2.1682834) (u:=2.1682848) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.07010725 <;> norm_num [cubicLog]
    · apply log_hi 1.07010726 <;> norm_num [Discount.lower]
  · refine B_linear (z:=10.8605) (m:=2.3851331) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.07738347 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel15 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 5 ≤ s) (hv : s ≤ 7.25) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=13.32) (w:=0.09065) (m:=2.589265) (b:=0.6119971) (r:=0.0148215)
    (c:=0.5709911) (e:=0.1499012) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.08427827 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.6119971) (m:=0.0148215) (t:=10.03106) (l:=2.4007138) (u:=2.4007158) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.07790823 <;> norm_num [cubicLog]
    · apply log_hi 1.07790824 <;> norm_num [Discount.lower]
  · refine B_linear (z:=19.65378) (m:=2.9782716) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.09753958 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel16 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 7.25 ≤ s) (hv : s ≤ 9.5) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=17.145) (w:=0.07043) (m:=2.8417043) (b:=0.6683981) (r:=0.0098939)
    (c:=0.8281152) (e:=0.1139685) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.0928657 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.6683981) (m:=0.0098939) (t:=13.19876) (l:=2.653153) (u:=2.653156) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.0864452 <;> norm_num [cubicLog]
    · apply log_hi 1.08644521 <;> norm_num [Discount.lower]
  · refine B_linear (z:=35.34641) (m:=3.5652016) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.11785582 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel17 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 9.5 ≤ s) (hv : s ≤ 14) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=22.8825) (w:=0.05277) (m:=3.1303687) (b:=0.7249962) (r:=0.0061903)
    (c:=1.1723141) (e:=0.0809207) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.10276883 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.7249962) (m:=0.0061903) (t:=17.95031) (l:=2.9418175) (u:=2.9418222) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.09629014 <;> norm_num [cubicLog]
    · apply log_hi 1.09629015 <;> norm_num [Discount.lower]
  · refine B_linear (z:=69.84313) (m:=4.2462629) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.14190209 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

end Radial
end Lieb
