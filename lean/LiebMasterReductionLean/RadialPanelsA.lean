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
theorem panel00 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.05187)
    (ha : 0.86 ≤ s) (hv : s ≤ 0.93) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.24743) (w:=0.24154) (m:=1.4463137) (b:=0.3366488) (r:=0.0671658)
    (c:= -0.2734) (e:=0.47) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.04623427 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3366488) (m:=0.0671658) (t:=3.14006) (l:=1.4207101) (u:=1.4207107) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.0453975 <;> norm_num [cubicLog]
    · apply log_hi 1.04539751 <;> norm_num [Discount.lower]
  · exact first_cost (by linarith) (by linarith)
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel01 {L s : ℝ} (hl : 1.05187 ≤ L) (hh : L ≤ 1.10375)
    (ha : 0.86 ≤ s) (hv : s ≤ 0.93) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.29931) (w:=0.25069) (m:=1.4584543) (b:=0.3249293) (r:=0.0709916)
    (c:= -0.2734) (e:=0.47) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.04663128 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3249293) (m:=0.0709916) (t:=2.98893) (l:=1.3835227) (u:=1.3835232) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04418334 <;> norm_num [cubicLog]
    · apply log_hi 1.04418335 <;> norm_num [Discount.lower]
  · exact first_cost (by linarith) (by linarith)
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel02 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.10375)
    (ha : 0.93 ≤ s) (hv : s ≤ 1) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.39237) (w:=0.23948) (m:=1.4798687) (b:=0.3393489) (r:=0.0663108)
    (c:= -0.2734) (e:=0.47) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.04733192 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3393489) (m:=0.0663108) (t:=3.17576) (l:=1.4292961) (u:=1.4292966) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04567803 <;> norm_num [cubicLog]
    · apply log_hi 1.04567804 <;> norm_num [Discount.lower]
  · exact first_cost (by linarith) (by linarith)
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel03 {L s : ℝ} (hl : 1.10375 ≤ L) (hh : L ≤ 1.2075)
    (ha : 0.86 ≤ s) (hv : s ≤ 1) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.43662) (w:=0.26047) (m:=1.4898925) (b:=0.3128319) (r:=0.0751446)
    (c:= -0.2734) (e:=0.47) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.04766004 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.3128319) (m:=0.0751446) (t:=2.83916) (l:=1.3452533) (u:=1.3452538) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.04293533 <;> norm_num [cubicLog]
    · apply log_hi 1.04293534 <;> norm_num [Discount.lower]
  · exact first_cost (by linarith) (by linarith)
  all_goals norm_num [margin,intercept,slope,signal]

set_option maxHeartbeats 1400000 in
theorem panel04 {L s : ℝ} (hl : 1.2075 ≤ L) (hh : L ≤ 1.415)
    (ha : 0.86 ≤ s) (hv : s ≤ 1) : PairScale.B s ≤ floor L s := by
  refine rectangle (g:=4.59225) (w:=0.28554) (m:=1.5243696) (b:=0.2837027) (r:=0.0860771)
    (c:= -0.2734) (e:=0.47) hl hh ha hv (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ ?_ ?_ ?_
  · apply log_lo 1.04878941 <;> norm_num [cubicLog]
  · intro y hy
    refine charge_support (b:=0.2837027) (m:=0.0860771) (t:=2.50219) (l:=1.2533882) (u:=1.2533887) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hy
    · apply log_lo 1.03994558 <;> norm_num [cubicLog]
    · apply log_hi 1.03994559 <;> norm_num [Discount.lower]
  · exact first_cost (by linarith) (by linarith)
  all_goals norm_num [margin,intercept,slope,signal]

end Radial
end Lieb
