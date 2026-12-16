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
theorem panel05 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 1 ≤ s) (hv : s ≤ 1.125) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.71375) (w:=0.25617) (m:=1.5504834) (b:=0.3181081) (r:=0.073307)
    (c:= -0.1340119) (e:=0.3308105) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.04964563 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3181081) (m:=0.073307) (t:=2.90373) (l:=1.3619324) (u:=1.3619329) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04347907 <;> norm_num [cubicLog]
    · apply log_hi 1.04347908 <;> norm_num [Discount.lower]
  · refine B_linear (z:=1.54488) (m:=0.4349465) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.01368487 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel06 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 1.125 ≤ s) (hv : s ≤ 1.25) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.92625) (w:=0.24512) (m:=1.5945776) (b:=0.3320258) (r:=0.0686525)
    (c:= -0.1442568) (e:=0.3399602) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.05109298 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3320258) (m:=0.0686525) (t:=3.07971) (l:=1.4060257) (u:=1.4060263) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04491789 <;> norm_num [cubicLog]
    · apply log_hi 1.0449179 <;> norm_num [Discount.lower]
  · refine B_linear (z:=1.68016) (m:=0.5188893) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.01634747 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel07 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 1.25 ≤ s) (hv : s ≤ 1.5) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=5.245) (w:=0.23022) (m:=1.657275) (b:=0.3517143) (r:=0.0625159)
    (c:= -0.1490481) (e:=0.3450215) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.0531544 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3517143) (m:=0.0625159) (t:=3.34369) (l:=1.4687238) (u:=1.4687243) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04696722 <;> norm_num [cubicLog]
    · apply log_hi 1.04696723 <;> norm_num [Discount.lower]
  · refine B_linear (z:=1.91691) (m:=0.6507146) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.02054299 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel08 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 1.5 ≤ s) (hv : s ≤ 1.75) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=5.67) (w:=0.21296) (m:=1.7351888) (b:=0.3759596) (r:=0.0556165)
    (c:= -0.1460779) (e:=0.3431702) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.05572175 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3759596) (m:=0.0556165) (t:=3.69565) (l:=1.5466361) (u:=1.5466367) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04951944 <;> norm_num [cubicLog]
    · apply log_hi 1.04951945 <;> norm_num [Discount.lower]
  · refine B_linear (z:=2.27766) (m:=0.8231488) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.0260571 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel09 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 1.75 ≤ s) (hv : s ≤ 2) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=6.095) (w:=0.19811) (m:=1.8074682) (b:=0.3981781) (r:=0.04987)
    (c:= -0.1302893) (e:=0.3342098) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.05810904 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3981781) (m:=0.04987) (t:=4.04762) (l:=1.6189166) (u:=1.6189173) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.05189274 <;> norm_num [cubicLog]
    · apply log_hi 1.05189275 <;> norm_num [Discount.lower]
  · refine B_linear (z:=2.69853) (m:=0.9927073) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.0315083 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

end Radial
end Lieb
