module

public import LiebMasterReductionLean.TransitionBox

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
set_option maxHeartbeats 1600000 in
theorem strip00 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.1 ≤ s) (ht : s ≤ 0.112) : Good L s := by
  refine panel (u:=0.06) (v:=0.07056) (a:=0.033) (b:=0.0305183) (m:=0.0014868)
    (c:=0.0050302) (w:=0.0610055) (e:=0.001108) (r:=0.4626952) (o:=0.0000003) (f:=0.4933801)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 17589 500000 3 9670670 10000000 (t:=0.967067)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 154013343 3125000000 4 9549697 10000000 (t:=0.9549697)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 17589 500000 3 9670673 10000000 (t:=0.9670673)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.081873) (m:=0.078694) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00246221 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.05979) (l:=0.0580703) (u:=0.0580709) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.00181635 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00181636 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9868852) (z:=1.000127) (m:=0.0001272)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00000397 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip01 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.112 ≤ s) (ht : s ≤ 0.128) : Good L s := by
  refine panel (u:=0.07056) (v:=0.08576) (a:=0.0392313) (b:=0.0357564) (m:=0.0020923)
    (c:=0.0070269) (w:=0.0714713) (e:=0.0015873) (r:=0.455388) (o:=0.0000003) (f:=0.4917056)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 330542925837 7812500000000 3 9608800 10000000 (t:=0.96088)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 1853356836027 31250000000000 4 9467068 10000000 (t:=0.9467068)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 330542925837 7812500000000 3 9608803 10000000 (t:=0.9608803)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.0978218) (m:=0.0933282) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00292076 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.0725) (l:=0.069992) (u:=0.0699927) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.00218965 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00218966 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9836169) (z:=1.0002094) (m:=0.0002097)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00000655 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip02 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.128 ≤ s) (ht : s ≤ 0.148) : Good L s := by
  refine panel (u:=0.08576) (v:=0.10656) (a:=0.0483686) (b:=0.0431595) (m:=0.0031579)
    (c:=0.0105018) (w:=0.086258) (e:=0.0024117) (r:=0.4452194) (o:=0.0000004) (f:=0.4891883)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 103608685159 1953125000000 4 9518361 10000000 (t:=0.9518361)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 1161852225037 15625000000000 4 9347751 10000000 (t:=0.9347751)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 103608685159 1953125000000 3 9518364 10000000 (t:=0.9518364)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.1214892) (m:=0.1146579) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00358948 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.09063) (l:=0.0867551) (u:=0.0867557) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.00271478 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00271479 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9787345) (z:=1.0003662) (m:=0.0003665)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00001145 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip03 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.148 ≤ s) (ht : s ≤ 0.174) : Good L s := by
  refine panel (u:=0.10656) (v:=0.13659) (a:=0.0611654) (b:=0.0529885) (m:=0.0050058)
    (c:=0.0164018) (w:=0.1058962) (e:=0.0038575) (r:=0.431216) (o:=0.0000004) (f:=0.4855812)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 268155535967 3906250000000 4 9392377 10000000 (t:=0.9392377)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 24089330062891 250000000000000 5 9182680 10000000 (t:=0.918268)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 268155535967 3906250000000 4 9392380 10000000 (t:=0.939238)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.1551969) (m:=0.1442712) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00451865 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.11689) (l:=0.1105479) (u:=0.1105485) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.0034606 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00346061 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9718211) (z:=1.0006785) (m:=0.0006785)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.0000212 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip04 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.174 ≤ s) (ht : s ≤ 0.207) : Good L s := by
  refine panel (u:=0.13659) (v:=0.1795725) (a:=0.0801783) (b:=0.0665056) (m:=0.0084868)
    (c:=0.0272228) (w:=0.1329121) (e:=0.0065106) (r:=0.4117217) (o:=0.0000007) (f:=0.4801473)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 46517712196239 500000000000000 5 9206944 10000000 (t:=0.9206944)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 523321842226149 4000000000000000 5 8943420 10000000 (t:=0.894342)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 46517712196239 500000000000000 4 9206947 10000000 (t:=0.9206947)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.2064877) (m:=0.1877138) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00588329 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.15586) (l:=0.1448443) (u:=0.144845) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.00453665 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00453666 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9615652) (z:=1.0013234) (m:=0.0013227)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00004133 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

end Transition
end Lieb
