module

public import LiebMasterReductionLean.WeakShift

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
set_option maxHeartbeats 1500000 in
theorem shift0 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.1 ≤ s) (ht : s ≤ 0.4) :
    B s ≤ radial L (k s) (L+k s*(1+s)+1.45) := by
  refine shift_panel (t:=1.45) (u:=0.06) (v:=0.54) (a:=0.393515) (b:=0.2807828) (m:=0.0936881)
    (c:=1.6936476) (w:=-0.2532745) (e:=0.1796571) (r:=0.139659) (o:=0.0000399) (f:=0.4872635)
    (g:=3.0685) (j:=0.329484) hl hh hs ht (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [PairScale.k]) (by norm_num [PairScale.k]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [der]) (by norm_num [der,intercept]) (by norm_num [der]) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Radial.log_lo 1.02925315 <;> norm_num [Radial.cubicLog]
  · apply Radial.log_lo 1.04103035 <;> norm_num [Radial.cubicLog]
  · intro x hx
    refine Radial.charge_support (t:=1.51139) (l:=0.9208362) (u:=0.9208368) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.02919417 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.02919418 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9868852) (z:=1.0126815) (m:=0.0126021)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00039389 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]
set_option maxHeartbeats 1500000 in
theorem shift1 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.4 ≤ s) (ht : s ≤ 0.86) :
    B s ≤ radial L (k s) (L+k s*(1+s)+1.45) := by
  refine shift_panel (t:=1.45) (u:=0.54) (v:=1.7) (a:=0.261562) (b:=0.2101378) (m:=0.4476517)
    (c:=1.7723885) (w:=-0.0963317) (e:=0.3022226) (r:=0.0789679) (o:=0.0106205) (f:=0.3356544)
    (g:=4.6165) (j:=0.2237592) hl hh hs ht (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [PairScale.k]) (by norm_num [PairScale.k]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    (by norm_num [der]) (by norm_num [der,intercept]) (by norm_num [der]) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply Radial.log_lo 1.03707785 <;> norm_num [Radial.cubicLog]
  · apply Radial.log_lo 1.05773813 <;> norm_num [Radial.cubicLog]
  · intro x hx
    refine Radial.charge_support (t:=2.71271) (l:=1.3117616) (u:=1.3117623) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.04184435 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.04184436 <;> norm_num [Discount.lower]
  · refine price (σ:=0.8310314) (z:=1.2379277) (m:=0.2134391)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00669226 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

end Transition
end Lieb
