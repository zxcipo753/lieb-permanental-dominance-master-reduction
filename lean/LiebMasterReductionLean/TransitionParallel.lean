module

public import LiebMasterReductionLean.TransitionHigh

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
set_option maxHeartbeats 1600000 in
theorem parallel {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.01)
    (hs : 0.74 ≤ s) (ht : s ≤ 0.86) : Good L s := by
  refine panel (u:=1.184) (v:=1.7) (a:=1.0300799) (b:=0.1812967) (m:=0.6326364)
    (c:=1.2484993) (w:=0.3967501) (e:=0.290915) (r:=0.0832401) (o:=0.0122677) (f:=0.242622)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 98506540837 31250000000 53 3766988 10000000 (t:=0.3766988)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 10743733357 2500000000 72 3232132 10000000 (t:=0.3232132)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 98506540837 31250000000 57 3766991 10000000 (t:=0.3766991)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=5.1925898) (m:=1.6472329) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.05282394 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=2.58269) (l:=1.2761136) (u:=1.2761142) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.04068438 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.04068439 <;> norm_num [Discount.lower]
  · refine price (σ:=0.6107307) (z:=1.258606) (m:=0.2300052)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00721355 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

theorem regular_good {L s : ℝ} (hl : 1 ≤ L) (hu : L ≤ 1.415)
    (hs : 0.1 ≤ s) (ht : s ≤ 0.86) (hr : 0.74 ≤ s → L < 1.24 → L ≤ 1.01) :
    Good L s ∨ (0.74 ≤ s ∧ 1.24 ≤ L) := by
  rcases le_total s 0.74 with hh|hh
  · exact Or.inl (low hl hu hs hh)
  rcases lt_or_ge L 1.24 with h|h
  · exact Or.inl (parallel hl (hr hh h) hh ht)
  exact Or.inr ⟨hh,h⟩

end Transition
end Lieb
