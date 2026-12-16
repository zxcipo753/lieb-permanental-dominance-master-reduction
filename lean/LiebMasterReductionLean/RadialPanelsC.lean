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
theorem panel10 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 2 ≤ s) (hv : s ≤ 2.5) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=6.7325) (w:=0.17935) (m:=1.9069462) (b:=0.4282369) (r:=0.042881)
    (c:= -0.0813588) (e:=0.312326) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.06140349 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.4282369) (m:=0.042881) (t:=4.57557) (l:=1.7183942) (u:=1.7183949) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.05516782 <;> norm_num [cubicLog]
    · apply log_hi 1.05516783 <;> norm_num [Discount.lower]
  · refine B_linear (z:=3.46513) (m:=1.2427504) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.03959992 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel11 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 2.5 ≤ s) (hv : s ≤ 3) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=7.5825) (w:=0.15925) (m:=2.0258424) (b:=0.4632393) (r:=0.0357527)
    (c:= -0.008993) (e:=0.2833886) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.06535448 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.4632393) (m:=0.0357527) (t:=5.2795) (l:=1.8372899) (u:=1.8372907) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.05909558 <;> norm_num [cubicLog]
    · apply log_hi 1.05909559 <;> norm_num [Discount.lower]
  · refine B_linear (z:=4.66762) (m:=1.5406497) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.04932311 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel12 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 3 ≤ s) (hv : s ≤ 3.5) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=8.4325) (w:=0.1432) (m:=2.1320926) (b:=0.4935559) (r:=0.0303545)
    (c:=0.0735832) (e:=0.2558252) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.06889768 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.4935559) (m:=0.0303545) (t:=5.98344) (l:=1.9435412) (u:=1.9435422) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.062618 <;> norm_num [cubicLog]
    · apply log_hi 1.06261801 <;> norm_num [Discount.lower]
  · refine B_linear (z:=6.11062) (m:=1.8100286) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.05819369 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel13 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (ha : 3.5 ≤ s) (hv : s ≤ 4) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=9.2825) (w:=0.13008) (m:=2.2281301) (b:=0.5201044) (r:=0.0261548)
    (c:=0.1588448) (e:=0.2314242) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.07211045 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.5201044) (m:=0.0261548) (t:=6.68737) (l:=2.039578) (u:=2.0395791) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.06581187 <;> norm_num [cubicLog]
    · apply log_hi 1.06581188 <;> norm_num [Discount.lower]
  · refine B_linear (z:=7.79413) (m:=2.0533713) (by linarith) ha hv
      (by norm_num) ?_ (by norm_num) (by norm_num)
    apply log_hi 1.06627135 <;> norm_num [Discount.lower]
  all_goals norm_num [margin,intercept,slope,signal]

end Radial
end Lieb
