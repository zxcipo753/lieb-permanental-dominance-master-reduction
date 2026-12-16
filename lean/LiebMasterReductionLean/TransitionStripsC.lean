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
theorem strip10 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.5 ≤ s) (ht : s ≤ 0.59) : Good L s := by
  refine panel (u:=0.8) (v:=0.944) (a:=0.6) (b:=0.1909351) (m:=0.2958345)
    (c:=0.6961746) (w:=0.3786685) (e:=0.1293154) (r:=0.1783747) (o:=0.0011219) (f:=0.3565808)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 33 25 27 5423423 10000000 (t:=0.5423423)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 218697 125000 33 4873145 10000000 (t:=0.4873145)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 33 25 26 5423426 10000000 (t:=0.5423426)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=3.169) (m:=1.1534165) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.03670173 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=1.11573) (l:=0.7493995) (u:=0.7494001) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.02369511 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.02369512 <;> norm_num [Discount.lower]
  · refine price (σ:=0.763143) (z:=1.0700846) (m:=0.067738)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00211905 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip11 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.59 ≤ s) (ht : s ≤ 0.66) : Good L s := by
  refine panel (u:=0.944) (v:=1.056) (a:=0.7504799) (b:=0.1945801) (m:=0.402456)
    (c:=0.9107523) (w:=0.3810657) (e:=0.1591968) (r:=0.1540036) (o:=0.0025998) (f:=0.3169094)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 117307513169 62500000000 36 4736979 10000000 (t:=0.4736979)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 594372576001 250000000000 45 4285520 10000000 (t:=0.428552)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 117307513169 62500000000 35 4736982 10000000 (t:=0.4736982)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=3.9388491) (m:=1.3708888) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.04377116 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=1.34576) (l:=0.8526092) (u:=0.8526099) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.02700217 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.02700218 <;> norm_num [Discount.lower]
  · refine price (σ:=0.7030972) (z:=1.1093038) (m:=0.103733)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00324691 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip12 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.66 ≤ s) (ht : s ≤ 0.705) : Good L s := by
  refine panel (u:=1.056) (v:=1.128) (a:=0.87648) (b:=0.1950278) (m:=0.4904465)
    (c:=1.0826438) (w:=0.3767269) (e:=0.1808849) (r:=0.1388494) (o:=0.0043189) (f:=0.2878717)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 23563617 9765625 46 4257716 10000000 (t:=0.4257716)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 28573248 9765625 52 3901350 10000000 (t:=0.390135)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 23563617 9765625 43 4257719 10000000 (t:=0.4257719)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=4.6531336) (m:=1.5375412) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.04922118 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=1.52157) (l:=0.9248814) (u:=0.924882) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.02932428 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.02932429 <;> norm_num [Discount.lower]
  · refine price (σ:=0.6585468) (z:=1.1438204) (m:=0.1343743)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00420802 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip13 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.705 ≤ s) (ht : s ≤ 0.73) : Good L s := by
  refine panel (u:=1.128) (v:=1.168) (a:=0.96162) (b:=0.1945414) (m:=0.5485284)
    (c:=1.1941704) (w:=0.3718751) (e:=0.1940807) (r:=0.130478) (o:=0.0057039) (f:=0.2703057)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 3513807561 1250000000 51 3974392 10000000 (t:=0.3974392)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 4129725171 1250000000 57 3683365 10000000 (t:=0.3683365)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 3513807561 1250000000 49 3974395 10000000 (t:=0.3974395)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=5.1717383) (m:=1.6432093) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.05269157 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=1.63287) (l:=0.968074) (u:=0.9680747) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.03071457 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.03071458 <;> norm_num [Discount.lower]
  · refine price (σ:=0.6312132) (z:=1.1675922) (m:=0.1549441)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00485374 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip14 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.73 ≤ s) (ht : s ≤ 0.74) : Good L s := by
  refine panel (u:=1.168) (v:=1.184) (a:=1.0103199) (b:=0.1942863) (m:=0.5804834)
    (c:=1.2562375) (w:=0.3686348) (e:=0.2006632) (r:=0.1265151) (o:=0.0064846) (f:=0.2612395)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 190738293921 62500000000 52 3825112 10000000 (t:=0.3825112)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 877755825921 250000000000 59 3576335 10000000 (t:=0.3576335)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 190738293921 62500000000 56 3825115 10000000 (t:=0.3825115)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=5.4814152) (m:=1.7013637) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.05460639 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=1.68974) (l:=0.9894442) (u:=0.9894449) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.03140313 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.03140314 <;> norm_num [Discount.lower]
  · refine price (σ:=0.6165116) (z:=1.1799746) (m:=0.1654931)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00518505 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

end Transition
end Lieb
