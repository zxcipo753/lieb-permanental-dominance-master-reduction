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
theorem strip05 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.207 ≤ s) (ht : s ≤ 0.25) : Good L s := by
  refine panel (u:=0.1795725) (v:=0.24375) (a:=0.108372) (b:=0.0843408) (m:=0.0152175)
    (c:=0.0472815) (w:=0.1686453) (e:=0.0115065) (r:=0.3847038) (o:=0.0000021) (f:=0.4720471)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 13186098158079 100000000000000 6 8936596 10000000 (t:=0.8936596)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 149092779 800000000 7 8599077 10000000 (t:=0.8599077)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 13186098158079 100000000000000 5 8936599 10000000 (t:=0.8936599)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.2852074) (m:=0.2509204) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00787208 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.21534) (l:=0.1950236) (u:=0.1950242) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.0061131 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00611311 <;> norm_num [Discount.lower]
  · refine price (σ:=0.94666) (z:=1.002718) (m:=0.0027146)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00008483 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip06 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.25 ≤ s) (ht : s ≤ 0.305) : Good L s := by
  refine panel (u:=0.24375) (v:=0.3393125) (a:=0.1523437) (b:=0.1075774) (m:=0.0291502)
    (c:=0.0865237) (w:=0.2154294) (e:=0.0210755) (r:=0.3479784) (o:=0.0000086) (f:=0.4595729)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 254413979 1280000000 7 8528097 10000000 (t:=0.8528097)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 9056785738453 32000000000000 8 8091454 10000000 (t:=0.8091454)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 254413979 1280000000 6 8528100 10000000 (t:=0.85281)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.4143272) (m:=0.3466543) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.01089183 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.30843) (l:=0.2688275) (u:=0.2688281) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.00843625 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.00843626 <;> norm_num [Discount.lower]
  · refine price (σ:=0.9244818) (z:=1.0058057) (m:=0.0057891)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00018092 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip07 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.305 ≤ s) (ht : s ≤ 0.37) : Good L s := by
  refine panel (u:=0.3393125) (v:=0.47175) (a:=0.2214014) (b:=0.1351484) (m:=0.0581207)
    (c:=0.1627683) (w:=0.2712055) (e:=0.0381594) (r:=0.3025483) (o:=0.0000371) (f:=0.4408504)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 5111017001783 16000000000000 9 7923694 10000000 (t:=0.7923694)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 912748304633 2000000000000 12 7377762 10000000 (t:=0.7377762)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 5111017001783 16000000000000 9 7923697 10000000 (t:=0.7923697)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.6327215) (m:=0.4902486) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.01543822 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.44919) (l:=0.3710043) (u:=0.371005) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.01166136 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.01166137 <;> norm_num [Discount.lower]
  · refine price (σ:=0.8924791) (z:=1.0122248) (m:=0.0121511)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00037979 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip08 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.37 ≤ s) (ht : s ≤ 0.44) : Good L s := by
  refine panel (u:=0.47175) (v:=0.638) (a:=0.3231487) (b:=0.1617282) (m:=0.1126053)
    (c:=0.2954505) (w:=0.3248945) (e:=0.0646105) (r:=0.2538002) (o:=0.000139) (f:=0.4155617)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 2127995587753 4000000000000 13 7121410 10000000 (t:=0.712141)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 188534646041 250000000000 17 6497929 10000000 (t:=0.6497929)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 2127995587753 4000000000000 13 7121413 10000000 (t:=0.7121413)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=1.9892543) (m:=0.6877602) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.02172513 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.64563) (l:=0.4981228) (u:=0.4981235) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.01568813 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.01568814 <;> norm_num [Discount.lower]
  · refine price (σ:=0.8510059) (z:=1.0239229) (m:=0.0236417)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00073907 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

set_option maxHeartbeats 1600000 in
theorem strip09 {L s : ℝ} (hl : 1 ≤ L) (hh : L ≤ 1.415)
    (hs : 0.44 ≤ s) (ht : s ≤ 0.5) : Good L s := by
  refine panel (u:=0.638) (v:=0.8) (a:=0.45936) (b:=0.1819651) (m:=0.19777)
    (c:=0.4905229) (w:=0.362933) (e:=0.0965558) (r:=0.2114692) (o:=0.0003835) (f:=0.386454)
    hl hh hs ht (by norm_num) (by norm_num [PairScale.k]) (by norm_num [PairScale.k])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact C_lower 8607258 9765625 19 6205135 10000000 (t:=0.6205135)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact C_lower 1501533 1250000 25 5607677 10000000 (t:=0.5607677)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · exact I_upper 8607258 9765625 20 6205138 10000000 (t:=0.6205138)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
      (by decide +kernel) (by norm_num)
  · refine normalizer (z:=2.5313776) (m:=0.9287641) (by linarith) (by norm_num) (by norm_num)
      ?_ (by norm_num) (by norm_num)
    apply Radial.log_hi 1.02944917 <;> norm_num [Discount.lower]
  · intro x hx
    refine Radial.charge_support (t:=0.8753) (l:=0.6287684) (u:=0.628769) (by norm_num) ?_ ?_
      (by norm_num) (by norm_num) hx
    · apply Radial.log_lo 1.01984333 <;> norm_num [Radial.cubicLog]
    · apply Radial.log_hi 1.01984334 <;> norm_num [Discount.lower]
  · refine price (σ:=0.8039716) (z:=1.0401909) (m:=0.0394047)
      (by linarith) hs (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      (by norm_num) (by norm_num)
    apply Radial.log_hi 1.00123215 <;> norm_num [Discount.lower]
  all_goals norm_num [margin]

end Transition
end Lieb
