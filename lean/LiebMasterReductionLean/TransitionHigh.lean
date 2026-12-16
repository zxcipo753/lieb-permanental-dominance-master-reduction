module

public import LiebMasterReductionLean.TransitionRadialBox

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
set_option maxHeartbeats 1500000 in
theorem high0 {L s : ℝ} (hl : 1.24 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.74 ≤ s) (ht : s ≤ 0.78) :
    B s ≤ radial L (k s) (L+k s*(1+s)) := by
  refine high_panel (u:=1.184) (v:=1.35) (a:=0.37299) (b:=0.2392363) (m:=0.2650776)
    (c:=1.6963258) (w:=-0.2259931) (e:=0.1995194) (r:=0.127194) (o:=0.0081496) (f:=0.2534996)
    (g:=3.55908) (j:=0.281469) hl hh hs ht (by norm_num)
    (by norm_num [PairScale.k]) (by norm_num [PairScale.k]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [der]) (by norm_num [der,intercept]) (by norm_num [der]) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Radial.log_lo 1.0380164 <;> norm_num [Radial.cubicLog]
  · apply Radial.log_lo 1.04275522 <;> norm_num [Radial.cubicLog]
  · intro x hx
    refine Radial.charge_support (t:=1.67979) (l:=0.985738) (u:=0.9857386) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.03128368 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.03128369 <;> norm_num [Discount.lower]
  · refine price (σ:=0.6107307) (z:=1.2045998) (m:=0.1861476)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00583406 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1500000 in
theorem high1 {L s : ℝ} (hl : 1.24 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.78 ≤ s) (ht : s ≤ 0.815) :
    B s ≤ radial L (k s) (L+k s*(1+s)) := by
  refine high_panel (u:=1.35) (v:=1.525) (a:=0.339259) (b:=0.2245782) (m:=0.3603122)
    (c:=1.7246018) (w:=-0.1853267) (e:=0.2290616) (r:=0.1108552) (o:=0.0106737) (f:=0.2374384)
    (g:=3.91294) (j:=0.2559689) hl hh hs ht (by norm_num)
    (by norm_num [PairScale.k]) (by norm_num [PairScale.k]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [der]) (by norm_num [der,intercept]) (by norm_num [der]) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Radial.log_lo 1.04122742 <;> norm_num [Radial.cubicLog]
  · apply Radial.log_lo 1.04573366 <;> norm_num [Radial.cubicLog]
  · intro x hx
    refine Radial.charge_support (t:=1.94645) (l:=1.0806009) (u:=1.0806015) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.03434542 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.03434543 <;> norm_num [Discount.lower]
  · refine price (σ:=0.5881875) (z:=1.2386116) (m:=0.2139915)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00670964 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1500000 in
theorem high2 {L s : ℝ} (hl : 1.24 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.815 ≤ s) (ht : s ≤ 0.838) :
    B s ≤ radial L (k s) (L+k s*(1+s)) := by
  refine high_panel (u:=1.525) (v:=1.64) (a:=0.314678) (b:=0.2124196) (m:=0.4374199)
    (c:=1.7462183) (w:=-0.1608676) (e:=0.2528432) (r:=0.099302) (o:=0.0128702) (f:=0.2248278)
    (g:=4.2186) (j:=0.2372431) hl hh hs ht (by norm_num)
    (by norm_num [PairScale.k]) (by norm_num [PairScale.k]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [der]) (by norm_num [der,intercept]) (by norm_num [der]) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Radial.log_lo 1.04433796 <;> norm_num [Radial.cubicLog]
  · apply Radial.log_lo 1.04760613 <;> norm_num [Radial.cubicLog]
  · intro x hx
    refine Radial.charge_support (t:=2.17735) (l:=1.1560472) (u:=1.1560478) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.03678697 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.03678698 <;> norm_num [Discount.lower]
  · refine price (σ:=0.5692314) (z:=1.2659283) (m:=0.235806)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00739615 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1500000 in
theorem high3 {L s : ℝ} (hl : 1.24 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.838 ≤ s) (ht : s ≤ 0.86) :
    B s ≤ radial L (k s) (L+k s*(1+s)) := by
  refine high_panel (u:=1.64) (v:=1.7) (a:=0.300635) (b:=0.2050335) (m:=0.4840459)
    (c:=1.7578766) (w:=-0.1479549) (e:=0.2673301) (r:=0.0928644) (o:=0.0148983) (f:=0.2159947)
    (g:=4.41566) (j:=0.226567) hl hh hs ht (by norm_num)
    (by norm_num [PairScale.k]) (by norm_num [PairScale.k]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [der]) (by norm_num [der,intercept]) (by norm_num [der]) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Radial.log_lo 1.04628727 <;> norm_num [Radial.cubicLog]
  · apply Radial.log_lo 1.0486804 <;> norm_num [Radial.cubicLog]
  · intro x hx
    refine Radial.charge_support (t:=2.32605) (l:=1.2017851) (u:=1.2017857) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.03826992 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.03826993 <;> norm_num [Discount.lower]
  · refine price (σ:=0.5571666) (z:=1.2897698) (m:=0.2544641)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.0079837 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

theorem high {L s : ℝ} (hl : 1.24 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.74 ≤ s) (ht : s ≤ 0.86) :
    B s ≤ radial L (k s) (L+k s*(1+s)) := by
  rcases le_total s 0.78 with u|u
  · exact high0 hl hh hs u
  rcases le_total s 0.815 with v|v
  · exact high1 hl hh u v
  rcases le_total s 0.838 with w|w
  · exact high2 hl hh v w
  exact high3 hl hh w ht

end Transition
end Lieb
