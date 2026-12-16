module

public import LiebMasterReductionLean.EdgeGainCert

/-!
# Soundness of the 4D branch-and-bound certificate checker for Lemma 6.1

Provides `EdgeBox`, `EdgeTree`, `clipBox`, `checkLeaf`, `checkTree`, and proves
`checkTree_sound` and `boxSound_split` so the six kernel-checked shards
`EdgeCoverCert0..5` assemble directly into the 4D scalar inequality on `[1/16, 1]`.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace EdgeCert

open Fixed

/-- Integer 4D box in `(p, q, h, z)` at grid scale `4096`. -/
structure EdgeBox where
  p0 : ℤ
  p1 : ℤ
  q0 : ℤ
  q1 : ℤ
  h0 : ℤ
  h1 : ℤ
  z0 : ℤ
  z1 : ℤ
  deriving Repr, DecidableEq

/-- Branch-and-bound cover tree splitting along axes `0=p, 1=q, 2=h, 3=z`. -/
inductive EdgeTree where
  | leaf
  | split (ax : Fin 4) (l r : EdgeTree)
  deriving Repr

/-- Feasible interior domain (`1/16 ≤ p ≤ q < 1`, `2*h > p`) for the 4D cover. -/
structure EdgeFeas (p q h w δ z : ℝ) : Prop where
  hp0 : 1 / 16 ≤ p
  hp1 : p < 1
  hq0 : p ≤ q
  hq1 : q < 1
  hw0 : 0 < w
  hw1 : w ≤ 1
  hh0 : 0 < h
  h2h_gt_p : p < 2 * h
  h2h_w : 2 * h ≤ w
  hhp : h ≤ p
  hhq : h ≤ q
  hδ0 : 0 ≤ δ
  hz0 : 0 ≤ z
  hz_eq : z = w ^ 2 * δ
  hzδ : z ≤ δ
  hzh : z ≤ h
  hz3 : z ≤ 1 / 3
  h1pδ : 0 ≤ 1 - p - δ
  h1qδ : 0 ≤ 1 - q - δ
  hpqδ : 0 ≤ p + q - 1 + δ - 2 * h + z
  hmin : min (2 * h) (1 / 3) ≤ p + q - 2 * h
  h2h_pq : 2 * h ≤ 1 + p - q
  h2h_pz : 2 * h - p ≤ z

/-- Membership of `(p, q, h, z)` in scaled integer box `b`. -/
structure InBox (b : EdgeBox) (p q h z : ℝ) : Prop where
  hp0 : (b.p0 : ℝ) / 4096 ≤ p
  hp1 : p ≤ (b.p1 : ℝ) / 4096
  hq0 : (b.q0 : ℝ) / 4096 ≤ q
  hq1 : q ≤ (b.q1 : ℝ) / 4096
  hh0 : (b.h0 : ℝ) / 4096 ≤ h
  hh1 : h ≤ (b.h1 : ℝ) / 4096
  hz0 : (b.z0 : ℝ) / 4096 ≤ z
  hz1 : z ≤ (b.z1 : ℝ) / 4096

/-- Target scalar inequality (Eq. (r6)) at `(p, q, h, δ, z)`. -/
def ScalarGoal (p q h δ z : ℝ) : Prop :=
  ∃ l : ℝ, (l = 1 ∨ l = 22 / 25) ∧
    ∀ x_i x_j : ℝ, 0 < x_i → 0 < x_j →
      gScore l p x_i + gScore l q x_j - TwoEnds.Ffn p (h / p) - TwoEnds.Ffn q (h / q) -
        (1 - l) * log ((h / p) * (h / q)) + 2 * (l * log l - l + 1) ≤
      (TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z) / (6 * h)

/-- Soundness predicate for a 4D box. -/
def BoxSound (b : EdgeBox) : Prop :=
  ∀ p q h w δ z, EdgeFeas p q h w δ z → InBox b p q h z → ScalarGoal p q h δ z

section Evaluators

/-- Upper bound on `2 * ((22/25) * log (22/25) - 22/25 + 1)`. -/
def pen88Hi : ℤ :=
  ceilDiv (44 * fastLogHi 22 25) 25 + (6 * U) / 25

lemma pen88Hi_sound :
    2 * ((22 / 25 : ℝ) * log (22 / 25) - 22 / 25 + 1) ≤ val pen88Hi := by
  have hfl := (fastLog_sound (by decide : 0 < 22) (by decide : 0 < 25)).2
  have h1 : (44 / 25 : ℝ) * log (22 / 25) ≤ val (ceilDiv (44 * fastLogHi 22 25) 25) := by
    have hmul : val (44 * fastLogHi 22 25) = 44 * val (fastLogHi 22 25) := by
      unfold val; push_cast; ring
    have ha : (44 / 25 : ℝ) * log (22 / 25) ≤ val (44 * fastLogHi 22 25) / (25 : ℤ) := by
      rw [hmul]; norm_num; linarith
    exact ha.trans (le_val_ceilDiv _ (by norm_num))
  have h2 : val ((6 * U) / 25) = 6 / 25 := by
    unfold val; norm_num [U, Fixed.unit]
  have hveq : val pen88Hi = val (ceilDiv (44 * fastLogHi 22 25) 25) + val ((6 * U) / 25) := by
    unfold pen88Hi val; push_cast; ring
  rw [hveq, h2]; linarith

def gRangeMax (loNum hiNum : ℤ) : ℤ × ℤ :=
  let b0 := min 239 ((max 0 (loNum - 256)) / 16).toNat
  let b1 := if hiNum > 256 then min 239 ((max 0 (hiNum - 257)) / 16).toNat else 0
  let b1' := max b0 b1
  edgeGTree.rangeMax b0 b1'

lemma gRangeMax_sound {loNum hiNum : ℤ} {p x : ℝ}
    (hlo : 256 ≤ loNum) (hhi : hiNum ≤ 4096)
    (hp0 : (loNum : ℝ) / 4096 ≤ p) (hp1 : p ≤ (hiNum : ℝ) / 4096)
    (hp_lt : p < 1) (hx : 0 < x) :
    gScore 1 p x ≤ val (gRangeMax loNum hiNum).1 ∧
    gScore (22 / 25) p x ≤ val (gRangeMax loNum hiNum).2 := by
  unfold gRangeMax
  set b0 := min 239 ((max 0 (loNum - 256)) / 16).toNat
  set b1 := if hiNum > 256 then min 239 ((max 0 (hiNum - 257)) / 16).toNat else 0
  set b1' := max b0 b1
  have hb0_le : b0 ≤ b1' := le_max_left _ _
  have hb1'_lt : b1' < 240 := by
    dsimp only [b1', b0, b1]; split_ifs <;> omega
  have hpGrid_b0 : pGrid b0 ≤ (loNum : ℝ) / 4096 := by
    unfold pGrid
    have hnat : (256 + 16 * b0 : ℤ) ≤ loNum := by dsimp only [b0]; omega
    have hnat_r : ((256 + 16 * b0 : ℕ) : ℝ) ≤ loNum := by exact_mod_cast hnat
    linarith
  have hpGrid_b1' : (hiNum : ℝ) / 4096 ≤ pGrid (b1' + 1) := by
    unfold pGrid
    have hnat : hiNum ≤ 256 + 16 * ((b1' + 1 : ℕ) : ℤ) := by
      dsimp only [b1', b0, b1]
      split_ifs with hgt
      · have hq : (hiNum - 257) / 16 ≤ 239 := by omega
        have hto : ((max 0 (hiNum - 257)) / 16).toNat = ((hiNum - 257) / 16).toNat := by
          rw [max_eq_right (by omega)]
        omega
      · omega
    have hnat_r : (hiNum : ℝ) ≤ ((256 + 16 * (b1' + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact gScore_le_GTree (hpGrid_b0.trans hp0) (hp1.trans hpGrid_b1') hp_lt hb0_le hb1'_lt hx

def psiAtLo (loNum : ℤ) : ℤ :=
  edgePsiTree.get (min 239 ((max 0 (loNum - 256)) / 16).toNat)

lemma psiAtLo_sound {loNum : ℤ} {p : ℝ}
    (hlo : 256 ≤ loNum) (hp0 : (loNum : ℝ) / 4096 ≤ p) (hp1 : p < 1) :
    val (psiAtLo loNum) ≤ TwoEnds.psi p := by
  unfold psiAtLo
  set b0 := min 239 ((max 0 (loNum - 256)) / 16).toNat
  have hb0_lt : b0 < 240 := by dsimp only [b0]; omega
  have hpGrid_b0 : pGrid b0 ≤ (loNum : ℝ) / 4096 := by
    unfold pGrid
    have hnat : (256 + 16 * b0 : ℤ) ≤ loNum := by dsimp only [b0]; omega
    have hnat_r : ((256 + 16 * b0 : ℕ) : ℝ) ≤ loNum := by exact_mod_cast hnat
    linarith
  exact psi_ge_edgePsiTree hb0_lt (hpGrid_b0.trans hp0) hp1

def fLoInt (p0 sNum sDen : ℤ) : ℤ :=
  if sNum ≥ sDen then 0
  else
    let psiLo := psiAtLo p0
    if 2 * sNum ≤ sDen then
      log2Lo / 3 + psiLo / 2
    else
      let a := sNum
      let d := sDen
      let r := d - a
      let t1 := (-a * fastLogHi a.toNat d.toNat - r * fastLogHi r.toNat d.toNat) / (3 * a)
      let t2 := ((4 * a - d) * r * psiLo) / (2 * a * d)
      let t3 := ceilDiv (r * log2Hi) (3 * a)
      t1 + t2 - t3

lemma fLoInt_sound {p0 sNum sDen : ℤ} {p s : ℝ}
    (hp0_ge : 256 ≤ p0) (hp0 : (p0 : ℝ) / 4096 ≤ p) (hp1 : p < 1)
    (hsNum : 0 < sNum) (hsDen : 0 < sDen)
    (hs0 : 0 < s) (hs_le : s ≤ (sNum : ℝ) / sDen) (hs1 : s ≤ 1) :
    val (fLoInt p0 sNum sDen) ≤ TwoEnds.Ffn p s := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp0
  unfold fLoInt
  split_ifs with hge hhalf
  · rw [Fixed.val_zero]; exact Ffn_nonneg hp_pos hp1 hs0 hs1
  · have hs'_le : (sNum : ℝ) / sDen ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hsDen) (by norm_num)]
      exact_mod_cast (by omega : sNum * 2 ≤ 1 * sDen)
    have hs_half : s ≤ 1 / 2 := hs_le.trans hs'_le
    have hF : TwoEnds.Ffn p s = TwoEnds.cFn p := by unfold TwoEnds.Ffn; rw [ite_eq_left hs_half]
    rw [hF]; unfold TwoEnds.cFn
    have hveq : val (log2Lo / 3 + psiAtLo p0 / 2) = val (log2Lo / 3) + val (psiAtLo p0 / 2) := by
      unfold val; push_cast; ring
    rw [hveq]
    have hl2 : val (log2Lo / 3) ≤ log 2 / 3 :=
      (val_floor_div_le log2Lo (by norm_num : (0 : ℤ) < 3)).trans (by norm_num; linarith [log2_bounds.1])
    have hp2 : val (psiAtLo p0 / 2) ≤ TwoEnds.psi p / 2 :=
      (val_floor_div_le _ (by norm_num : (0 : ℤ) < 2)).trans (by norm_num; linarith [psiAtLo_sound hp0_ge hp0 hp1])
    linarith
  · have hlt : sNum < sDen := by omega
    have hgt : sDen < 2 * sNum := by omega
    set a := sNum
    set d := sDen
    set r := d - a
    have hr_pos : 0 < r := by omega
    set s' : ℝ := (a : ℝ) / d
    have hs'_pos : 0 < s' := by dsimp only [s']; positivity
    have hs'_gt : 1 / 2 < s' := by
      dsimp only [s']; rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hsDen)]
      exact_mod_cast (by omega : 1 * d < a * 2)
    have hs'_lt1 : s' < 1 := by
      dsimp only [s']; rw [div_lt_one (by exact_mod_cast hsDen)]; exact_mod_cast hlt
    have hanti : TwoEnds.Ffn p s' ≤ TwoEnds.Ffn p s := Ffn_anti_s hp_pos hp1 hs0 hs_le hs'_lt1.le
    refine le_trans ?_ hanti
    have hF_eq : TwoEnds.Ffn p s' =
        (-(a : ℝ) * log ((a : ℝ) / d) - (r : ℝ) * log ((r : ℝ) / d)) / (3 * (a : ℝ)) +
        ((4 * (a : ℝ) - d) * r / (2 * a * d)) * TwoEnds.psi p -
        ((r : ℝ) / (3 * a)) * log 2 := by
      unfold TwoEnds.Ffn TwoEnds.binH TwoEnds.cFn
      rw [ite_eq_right (not_le.mpr hs'_gt)]
      have h1s' : 1 - s' = (r : ℝ) / d := by
        dsimp only [s', r]; push_cast; field_simp [(by exact_mod_cast hsDen.ne' : (d : ℝ) ≠ 0)]
      rw [h1s']
      dsimp only [s']
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast hsNum.ne'
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hsDen.ne'
      field_simp [ha_ne, hd_ne]; ring
    rw [hF_eq]
    have ha_r : (0 : ℝ) < a := by exact_mod_cast hsNum
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hsDen
    have hr_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
    have hfl_a : log ((a : ℝ) / d) ≤ val (fastLogHi a.toNat d.toNat) := by
      have h := (fastLog_sound (by omega : 0 < a.toNat) (by omega : 0 < d.toNat)).2
      have hc : (a.toNat : ℝ) / (d.toNat : ℝ) = (a : ℝ) / d := by
        rw [← Int.cast_natCast a.toNat, Int.toNat_of_nonneg hsNum.le,
            ← Int.cast_natCast d.toNat, Int.toNat_of_nonneg hsDen.le]
      rwa [hc] at h
    have hfl_r : log ((r : ℝ) / d) ≤ val (fastLogHi r.toNat d.toNat) := by
      have h := (fastLog_sound (by omega : 0 < r.toNat) (by omega : 0 < d.toNat)).2
      have hc : (r.toNat : ℝ) / (d.toNat : ℝ) = (r : ℝ) / d := by
        rw [← Int.cast_natCast r.toNat, Int.toNat_of_nonneg hr_pos.le,
            ← Int.cast_natCast d.toNat, Int.toNat_of_nonneg hsDen.le]
      rwa [hc] at h
    have ht1 : val ((-a * fastLogHi a.toNat d.toNat - r * fastLogHi r.toNat d.toNat) / (3 * a)) ≤
        (-(a : ℝ) * log ((a : ℝ) / d) - (r : ℝ) * log ((r : ℝ) / d)) / (3 * (a : ℝ)) := by
      have h1 := val_floor_div_le (-a * fastLogHi a.toNat d.toNat - r * fastLogHi r.toNat d.toNat) (by omega : 0 < 3 * a)
      have h2 : val (-a * fastLogHi a.toNat d.toNat - r * fastLogHi r.toNat d.toNat) / ((3 * a : ℤ) : ℝ) =
          (-(a : ℝ) * val (fastLogHi a.toNat d.toNat) - (r : ℝ) * val (fastLogHi r.toNat d.toNat)) / (3 * (a : ℝ)) := by
        unfold val; push_cast; ring
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    have ht2 : val (((4 * a - d) * r * psiAtLo p0) / (2 * a * d)) ≤
        ((4 * (a : ℝ) - d) * r / (2 * a * d)) * TwoEnds.psi p := by
      have h1 := val_floor_div_le ((4 * a - d) * r * psiAtLo p0) (by nlinarith : 0 < 2 * a * d)
      have h2 : val ((4 * a - d) * r * psiAtLo p0) / ((2 * a * d : ℤ) : ℝ) =
          ((4 * (a : ℝ) - d) * r / (2 * a * d)) * val (psiAtLo p0) := by
        unfold val; push_cast; ring
      rw [h2] at h1
      have hcoeff : 0 ≤ (4 * (a : ℝ) - d) * r / (2 * a * d) := by
        have h4 : (0 : ℝ) < 4 * a - d := by exact_mod_cast (by omega : 0 < 4 * a - d)
        positivity
      exact h1.trans (mul_le_mul_of_nonneg_left (psiAtLo_sound hp0_ge hp0 hp1) hcoeff)
    have ht3 : ((r : ℝ) / (3 * a)) * log 2 ≤ val (ceilDiv (r * log2Hi) (3 * a)) := by
      have h1 := le_val_ceilDiv (r * log2Hi) (by omega : 0 < 3 * a)
      have h2 : val (r * log2Hi) / ((3 * a : ℤ) : ℝ) = ((r : ℝ) / (3 * a)) * val log2Hi := by
        unfold val; push_cast; ring
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_left log2_bounds.2 (by positivity)).trans h1
    have hveq : val ((-a * fastLogHi a.toNat d.toNat - r * fastLogHi r.toNat d.toNat) / (3 * a) +
        ((4 * a - d) * r * psiAtLo p0) / (2 * a * d) - ceilDiv (r * log2Hi) (3 * a)) =
        val ((-a * fastLogHi a.toNat d.toNat - r * fastLogHi r.toNat d.toNat) / (3 * a)) +
        val (((4 * a - d) * r * psiAtLo p0) / (2 * a * d)) - val (ceilDiv (r * log2Hi) (3 * a)) := by
      unfold val; push_cast; ring
    dsimp only [a, d, r] at hveq ht1 ht2 ht3 ⊢
    rw [hveq]; linarith

def divPlusLo (xLo yHi aHi bLo : ℤ) : ℤ :=
  if xLo ≤ 0 ∨ aHi ≤ 0 ∨ xLo * bLo ≤ yHi * aHi then 0
  else
    let sAB := aHi + bLo
    let sXY := xLo + yHi
    let t1 := xLo * fastLogLo (xLo * sAB).toNat (aHi * sXY).toNat
    let t2 := if yHi > 0 then yHi * fastLogLo (yHi * sAB).toNat (bLo * sXY).toNat else 0
    max 0 ((t1 + t2) / 4096)

lemma divPlusLo_sound {xLo yHi aHi bLo : ℤ} {x y a b : ℝ}
    (hx : 0 ≤ x) (hxLo : (xLo : ℝ) / 4096 ≤ x)
    (hy : 0 ≤ y) (hyHi : y ≤ (yHi : ℝ) / 4096)
    (ha : 0 ≤ a) (haHi : a ≤ (aHi : ℝ) / 4096)
    (hb : 0 ≤ b) (hbLo : (bLo : ℝ) / 4096 ≤ b)
    (haPos : 0 < xLo → 0 < a) :
    val (divPlusLo xLo yHi aHi bLo) ≤ TwoEnds.divPlus x y a b := by
  by_cases hguard : xLo ≤ 0 ∨ aHi ≤ 0 ∨ xLo * bLo ≤ yHi * aHi
  · rw [divPlusLo, ite_eq_left hguard, Fixed.val_zero]
    exact TwoEnds.divPlus_nonneg hx hy ha hb
  · rw [divPlusLo, ite_eq_right hguard]
    push Not at hguard
    obtain ⟨hxLo_pos, haHi_pos, hstrict⟩ := hguard
    have hyHi_nn : 0 ≤ yHi := by
      have : (0 : ℝ) ≤ (yHi : ℝ) / 4096 := hy.trans hyHi
      have : (0 : ℝ) ≤ yHi := by linarith
      exact_mod_cast this
    have hbLo_pos : 0 < bLo := by nlinarith
    have ha_pos : 0 < a := haPos hxLo_pos
    have hxLo_r : 0 < (xLo : ℝ) / 4096 := by positivity
    have hyHi_r : 0 ≤ (yHi : ℝ) / 4096 := by positivity
    have haHi_r : 0 < (aHi : ℝ) / 4096 := by positivity
    have hbLo_r : 0 < (bLo : ℝ) / 4096 := by positivity
    -- Monotonicity reduction to box corners
    have hmono : TwoEnds.divPlus ((xLo : ℝ) / 4096) ((yHi : ℝ) / 4096) ((aHi : ℝ) / 4096) ((bLo : ℝ) / 4096) ≤
        TwoEnds.divPlus x y a b := by
      have h1 := TwoEnds.divPlus_mono_x hxLo_r.le hxLo hyHi_r haHi_r.le hbLo_r.le
      have h2 := TwoEnds.divPlus_anti_y hx hy hyHi haHi_r.le hbLo_r.le
      have h3 := TwoEnds.divPlus_anti_a hx hy ha_pos haHi hbLo_r.le
      have h4 := TwoEnds.divPlus_mono_b hx hy ha hbLo_r.le hbLo
      exact h1.trans (h2.trans (h3.trans h4))
    refine le_trans ?_ hmono
    set sAB := aHi + bLo
    set sXY := xLo + yHi
    have hsAB_pos : 0 < sAB := by omega
    have hsXY_pos : 0 < sXY := by omega
    set t1 := xLo * fastLogLo (xLo * sAB).toNat (aHi * sXY).toNat
    set t2 := if yHi > 0 then yHi * fastLogLo (yHi * sAB).toNat (bLo * sXY).toNat else 0
    change val (max 0 ((t1 + t2) / 4096)) ≤ _
    rcases le_total 0 ((t1 + t2) / 4096) with hnn | hneg
    · rw [max_eq_right hnn]
      have hguard_r : ¬ ((xLo : ℝ) / 4096 ≤ 0 ∨ (aHi : ℝ) / 4096 ≤ 0 ∨
          (xLo : ℝ) / 4096 * ((bLo : ℝ) / 4096) ≤ (yHi : ℝ) / 4096 * ((aHi : ℝ) / 4096)) := by
        push Not
        refine ⟨hxLo_r, haHi_r, ?_⟩
        have hstrict_r : (yHi : ℝ) * aHi < (xLo : ℝ) * bLo := by exact_mod_cast hstrict
        nlinarith
      unfold TwoEnds.divPlus
      rw [ite_eq_right hguard_r]
      have hfl1 : val (fastLogLo (xLo * sAB).toNat (aHi * sXY).toNat) ≤
          log (((xLo : ℝ) / 4096 * ((aHi : ℝ) / 4096 + (bLo : ℝ) / 4096)) /
            ((aHi : ℝ) / 4096 * ((xLo : ℝ) / 4096 + (yHi : ℝ) / 4096))) := by
        have hp1 : 0 < xLo * sAB := mul_pos hxLo_pos hsAB_pos
        have hp2 : 0 < aHi * sXY := mul_pos haHi_pos hsXY_pos
        have h := (fastLog_sound (by omega : 0 < (xLo * sAB).toNat) (by omega : 0 < (aHi * sXY).toNat)).1
        have hc : ((xLo * sAB).toNat : ℝ) / ((aHi * sXY).toNat : ℝ) =
            ((xLo : ℝ) / 4096 * ((aHi : ℝ) / 4096 + (bLo : ℝ) / 4096)) /
            ((aHi : ℝ) / 4096 * ((xLo : ℝ) / 4096 + (yHi : ℝ) / 4096)) := by
          rw [← Int.cast_natCast (xLo * sAB).toNat, Int.toNat_of_nonneg hp1.le,
              ← Int.cast_natCast (aHi * sXY).toNat, Int.toNat_of_nonneg hp2.le]
          dsimp only [sAB, sXY]; push_cast
          have h1 : (aHi : ℝ) ≠ 0 := by exact_mod_cast haHi_pos.ne'
          have h2 : (xLo : ℝ) + yHi ≠ 0 := by exact_mod_cast hsXY_pos.ne'
          field_simp [h1, h2]
        rwa [hc] at h
      have ht2_le : val t2 ≤ (yHi : ℝ) *
          log (((yHi : ℝ) / 4096 * ((aHi : ℝ) / 4096 + (bLo : ℝ) / 4096)) /
            ((bLo : ℝ) / 4096 * ((xLo : ℝ) / 4096 + (yHi : ℝ) / 4096))) := by
        dsimp only [t2]
        split_ifs with hypos
        · have hp3 : 0 < yHi * sAB := mul_pos hypos hsAB_pos
          have hp4 : 0 < bLo * sXY := mul_pos hbLo_pos hsXY_pos
          have h := (fastLog_sound (by omega : 0 < (yHi * sAB).toNat) (by omega : 0 < (bLo * sXY).toNat)).1
          have hc : ((yHi * sAB).toNat : ℝ) / ((bLo * sXY).toNat : ℝ) =
              ((yHi : ℝ) / 4096 * ((aHi : ℝ) / 4096 + (bLo : ℝ) / 4096)) /
              ((bLo : ℝ) / 4096 * ((xLo : ℝ) / 4096 + (yHi : ℝ) / 4096)) := by
            rw [← Int.cast_natCast (yHi * sAB).toNat, Int.toNat_of_nonneg (mul_pos hypos hsAB_pos).le,
                ← Int.cast_natCast (bLo * sXY).toNat, Int.toNat_of_nonneg (mul_pos hbLo_pos hsXY_pos).le]
            dsimp only [sAB, sXY]; push_cast
            have h1 : (bLo : ℝ) ≠ 0 := by exact_mod_cast hbLo_pos.ne'
            have h2 : (xLo : ℝ) + yHi ≠ 0 := by exact_mod_cast hsXY_pos.ne'
            field_simp [h1, h2]
          rw [hc] at h
          have hveq : val (yHi * fastLogLo (yHi * sAB).toNat (bLo * sXY).toNat) =
              (yHi : ℝ) * val (fastLogLo (yHi * sAB).toNat (bLo * sXY).toNat) := by
            unfold val; push_cast; ring
          rw [hveq]
          exact mul_le_mul_of_nonneg_left h (by exact_mod_cast hypos.le)
        · have hy0 : yHi = 0 := by omega
          rw [hy0, Fixed.val_zero]; simp
      have hdiv := val_floor_div_le (t1 + t2) (by norm_num : (0 : ℤ) < 4096)
      have hveq : val (t1 + t2) / (4096 : ℤ) = (val t1 + val t2) / 4096 := by
        unfold val; push_cast; ring
      have ht1_eq : val t1 = (xLo : ℝ) * val (fastLogLo (xLo * sAB).toNat (aHi * sXY).toNat) := by
        dsimp only [t1]; unfold val; push_cast; ring
      rw [hveq, ht1_eq] at hdiv
      have hsum : ((xLo : ℝ) * val (fastLogLo (xLo * sAB).toNat (aHi * sXY).toNat) + val t2) / 4096 ≤
          (xLo : ℝ) / 4096 * log (((xLo : ℝ) / 4096 * ((aHi : ℝ) / 4096 + (bLo : ℝ) / 4096)) /
            ((aHi : ℝ) / 4096 * ((xLo : ℝ) / 4096 + (yHi : ℝ) / 4096))) +
          (yHi : ℝ) / 4096 * log (((yHi : ℝ) / 4096 * ((aHi : ℝ) / 4096 + (bLo : ℝ) / 4096)) /
            ((bLo : ℝ) / 4096 * ((xLo : ℝ) / 4096 + (yHi : ℝ) / 4096))) := by
        have hx_r : (0 : ℝ) ≤ xLo := by exact_mod_cast hxLo_pos.le
        nlinarith [mul_le_mul_of_nonneg_left hfl1 hx_r, ht2_le]
      exact hdiv.trans hsum
    · rw [max_eq_left hneg, Fixed.val_zero]
      exact TwoEnds.divPlus_nonneg hxLo_r.le hyHi_r haHi_r.le hbLo_r.le

end Evaluators

section ClipAndCheck

/-- One outward-rounded linear-constraint propagation pass on an `EdgeBox`. -/
def clipStep (b : EdgeBox) : Option EdgeBox :=
  let p0 := max b.p0 256
  let q0 := max b.q0 p0
  let p1 := min b.p1 (min b.q1 4096)
  let q1 := min b.q1 4096
  let h0 := max b.h0 (p0 / 2)
  let h1 := min b.h1 (min p1 (min (ceilDiv (4096 + p1 - q0) 2) 2048))
  let p1 := min p1 (2 * h1)
  let q1 := min q1 (4096 + p1 - 2 * h0)
  let p0 := max p0 (q0 + 2 * h0 - 4096)
  let hCapMin := max (ceilDiv (p1 + q1) 4) (ceilDiv (3 * (p1 + q1) - 4096) 6)
  let h1 := min h1 hCapMin
  let pqLb := min (4 * h0) (2 * h0 + 1365)
  let q0 := max q0 (pqLb - p1)
  let p0 := max p0 (pqLb - q1)
  let z0 := max b.z0 (max 0 (2 * h0 - p1))
  let z1 := min b.z1 (min h1 (min (4096 - q0) 1366))
  let h1 := min h1 (ceilDiv (p1 + z1) 2)
  let p0 := max p0 (2 * h0 - z1)
  let q1 := min q1 (4096 - z0)
  let h0 := max h0 z0
  if p0 > p1 ∨ q0 > q1 ∨ h0 > h1 ∨ z0 > z1 then none
  else some ⟨p0, p1, q0, q1, h0, h1, z0, z1⟩

/-- Full 3-pass clipping + exact feasibility rejection. -/
def clipBox (b : EdgeBox) : Option EdgeBox :=
  match clipStep b with
  | none => none
  | some b1 =>
    match clipStep b1 with
    | none => none
    | some b2 =>
      match clipStep b2 with
      | none => none
      | some b3 =>
        if b3.p0 > b3.p1 ∨ b3.q0 > b3.q1 ∨ b3.h0 > b3.h1 ∨ b3.z0 > b3.z1 ∨
           b3.h1 ≤ 0 ∨ b3.p0 ≥ 4096 ∨ b3.q0 ≥ 4096 ∨ 2 * b3.h1 ≤ b3.p0 ∨
           3 * b3.z0 > 4096 ∨ 2 * b3.h0 > 4096 + b3.p1 - b3.q0 ∨
           2 * b3.h0 - b3.p1 > b3.z1 ∨ b3.p0 > b3.q1 ∨
           (4 * b3.h0 > b3.p1 + b3.q1 ∧ 6 * b3.h0 + 4096 > 3 * (b3.p1 + b3.q1)) then none
        else some b3

lemma clipStep_sound {b : EdgeBox} {p q h w δ z : ℝ}
    (hf : EdgeFeas p q h w δ z) (hb : InBox b p q h z) :
    ∃ b', clipStep b = some b' ∧ InBox b' p q h z ∧
      256 ≤ b'.p0 ∧ b'.p1 ≤ 4096 ∧ 256 ≤ b'.q0 ∧ b'.q1 ≤ 4096 := by
  have h1 : (max b.p0 256 : ℤ) / (4096 : ℝ) ≤ p := by
    rcases le_total b.p0 256 with hle | hge
    · rw [max_eq_right hle]; norm_num; exact hf.hp0
    · rw [max_eq_left hge]; exact hb.hp0
  set p0a := max b.p0 256
  have h2 : (max b.q0 p0a : ℤ) / (4096 : ℝ) ≤ q := by
    rcases le_total b.q0 p0a with hle | hge
    · rw [max_eq_right hle]; exact h1.trans hf.hq0
    · rw [max_eq_left hge]; exact hb.hq0
  set q0a := max b.q0 p0a
  have h3 : p ≤ (min b.p1 (min b.q1 4096) : ℤ) / (4096 : ℝ) := by
    have h4096 : p ≤ (4096 : ℤ) / (4096 : ℝ) := by norm_num; exact hf.hp1.le
    have hq1 : p ≤ (b.q1 : ℝ) / 4096 := hf.hq0.trans hb.hq1
    have hmin1 : p ≤ (min b.q1 4096 : ℤ) / (4096 : ℝ) := by
      rcases le_total b.q1 4096 with hle | hge
      · rw [min_eq_left hle]; exact hq1
      · rw [min_eq_right hge]; exact h4096
    rcases le_total b.p1 (min b.q1 4096) with hle | hge
    · rw [min_eq_left hle]; exact hb.hp1
    · rw [min_eq_right hge]; exact hmin1
  set p1a := min b.p1 (min b.q1 4096)
  have h4 : q ≤ (min b.q1 4096 : ℤ) / (4096 : ℝ) := by
    rcases le_total b.q1 4096 with hle | hge
    · rw [min_eq_left hle]; exact hb.hq1
    · rw [min_eq_right hge]; norm_num; exact hf.hq1.le
  set q1a := min b.q1 4096
  have h5 : (max b.h0 (p0a / 2) : ℤ) / (4096 : ℝ) ≤ h := by
    have hfl : ((p0a / 2 : ℤ) : ℝ) / 4096 ≤ h := by
      have ha := int_floor_div_le p0a (by norm_num : (0 : ℤ) < 2)
      linarith [hf.h2h_gt_p]
    rcases le_total b.h0 (p0a / 2) with hle | hge
    · rw [max_eq_right hle]; exact hfl
    · rw [max_eq_left hge]; exact hb.hh0
  set h0a := max b.h0 (p0a / 2)
  have h6 : h ≤ (min b.h1 (min p1a (min (ceilDiv (4096 + p1a - q0a) 2) 2048)) : ℤ) / (4096 : ℝ) := by
    have hc1 : h ≤ (2048 : ℤ) / (4096 : ℝ) := by norm_num; linarith [hf.h2h_w, hf.hw1]
    have hc2 : h ≤ (ceilDiv (4096 + p1a - q0a) 2 : ℤ) / (4096 : ℝ) := by
      have ha := int_le_ceilDiv (4096 + p1a - q0a) (by norm_num : (0 : ℤ) < 2)
      push_cast at ha
      linarith [hf.h2h_pq]
    have hc3 : h ≤ (p1a : ℝ) / 4096 := hf.hhp.trans h3
    have hm1 : h ≤ (min (ceilDiv (4096 + p1a - q0a) 2) 2048 : ℤ) / (4096 : ℝ) := by
      rcases le_total (ceilDiv (4096 + p1a - q0a) 2) 2048 with hle | hge
      · rw [min_eq_left hle]; exact hc2
      · rw [min_eq_right hge]; exact hc1
    have hm2 : h ≤ (min p1a (min (ceilDiv (4096 + p1a - q0a) 2) 2048) : ℤ) / (4096 : ℝ) := by
      rcases le_total p1a (min (ceilDiv (4096 + p1a - q0a) 2) 2048) with hle | hge
      · rw [min_eq_left hle]; exact hc3
      · rw [min_eq_right hge]; exact hm1
    rcases le_total b.h1 (min p1a (min (ceilDiv (4096 + p1a - q0a) 2) 2048)) with hle | hge
    · rw [min_eq_left hle]; exact hb.hh1
    · rw [min_eq_right hge]; exact hm2
  set h1a := min b.h1 (min p1a (min (ceilDiv (4096 + p1a - q0a) 2) 2048))
  have h7 : p ≤ (min p1a (2 * h1a) : ℤ) / (4096 : ℝ) := by
    have h2h : p ≤ ((2 * h1a : ℤ) : ℝ) / 4096 := by push_cast; linarith [hf.h2h_gt_p]
    rcases le_total p1a (2 * h1a) with hle | hge
    · rw [min_eq_left hle]; exact h3
    · rw [min_eq_right hge]; exact h2h
  set p1b := min p1a (2 * h1a)
  have h8 : q ≤ (min q1a (4096 + p1b - 2 * h0a) : ℤ) / (4096 : ℝ) := by
    have hq_le : q ≤ ((4096 + p1b - 2 * h0a : ℤ) : ℝ) / 4096 := by push_cast; linarith [hf.h2h_pq]
    rcases le_total q1a (4096 + p1b - 2 * h0a) with hle | hge
    · rw [min_eq_left hle]; exact h4
    · rw [min_eq_right hge]; exact hq_le
  set q1b := min q1a (4096 + p1b - 2 * h0a)
  have h9 : (max p0a (q0a + 2 * h0a - 4096) : ℤ) / (4096 : ℝ) ≤ p := by
    have hp_ge : ((q0a + 2 * h0a - 4096 : ℤ) : ℝ) / 4096 ≤ p := by push_cast; linarith [hf.h2h_pq]
    rcases le_total p0a (q0a + 2 * h0a - 4096) with hle | hge
    · rw [max_eq_right hle]; exact hp_ge
    · rw [max_eq_left hge]; exact h1
  set p0b := max p0a (q0a + 2 * h0a - 4096)
  set hCapMin := max (ceilDiv (p1b + q1b) 4) (ceilDiv (3 * (p1b + q1b) - 4096) 6)
  have h10 : h ≤ (min h1a hCapMin : ℤ) / (4096 : ℝ) := by
    have hc_min : h ≤ (hCapMin : ℝ) / 4096 := by
      rcases le_total (2 * h) (1 / 3) with hle | hge
      · have h4h : 4 * h ≤ p + q := by have := hf.hmin; rw [min_eq_left hle] at this; linarith
        have ha := int_le_ceilDiv (p1b + q1b) (by norm_num : (0 : ℤ) < 4)
        push_cast at ha
        have hle1 : h ≤ (ceilDiv (p1b + q1b) 4 : ℤ) / (4096 : ℝ) := by linarith
        exact hle1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by norm_num))
      · have h6h : 6 * h ≤ 3 * (p + q) - 1 := by have := hf.hmin; rw [min_eq_right hge] at this; linarith
        have ha := int_le_ceilDiv (3 * (p1b + q1b) - 4096) (by norm_num : (0 : ℤ) < 6)
        push_cast at ha
        have hle2 : h ≤ (ceilDiv (3 * (p1b + q1b) - 4096) 6 : ℤ) / (4096 : ℝ) := by linarith
        exact hle2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by norm_num))
    rcases le_total h1a hCapMin with hle | hge
    · rw [min_eq_left hle]; exact h6
    · rw [min_eq_right hge]; exact hc_min
  set h1b := min h1a hCapMin
  set pqLb := min (4 * h0a) (2 * h0a + 1365)
  have hpq_ge : (pqLb : ℝ) / 4096 ≤ p + q := by
    rcases le_total (2 * h) (1 / 3) with hle | hge
    · have h4h : 4 * h ≤ p + q := by have := hf.hmin; rw [min_eq_left hle] at this; linarith
      have h1' : (pqLb : ℝ) / 4096 ≤ ((4 * h0a : ℤ) : ℝ) / 4096 :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by norm_num)
      push_cast at h1'; linarith
    · have h6h : 2 * h + 1 / 3 ≤ p + q := by have := hf.hmin; rw [min_eq_right hge] at this; linarith
      have h1' : (pqLb : ℝ) / 4096 ≤ ((2 * h0a + 1365 : ℤ) : ℝ) / 4096 :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by norm_num)
      push_cast at h1'; linarith
  have h11 : (max q0a (pqLb - p1b) : ℤ) / (4096 : ℝ) ≤ q := by
    have hq' : ((pqLb - p1b : ℤ) : ℝ) / 4096 ≤ q := by push_cast; linarith
    rcases le_total q0a (pqLb - p1b) with hle | hge
    · rw [max_eq_right hle]; exact hq'
    · rw [max_eq_left hge]; exact h2
  set q0b := max q0a (pqLb - p1b)
  have h12 : (max p0b (pqLb - q1b) : ℤ) / (4096 : ℝ) ≤ p := by
    have hp' : ((pqLb - q1b : ℤ) : ℝ) / 4096 ≤ p := by push_cast; linarith
    rcases le_total p0b (pqLb - q1b) with hle | hge
    · rw [max_eq_right hle]; exact hp'
    · rw [max_eq_left hge]; exact h9
  set p0c := max p0b (pqLb - q1b)
  have h13 : (max b.z0 (max 0 (2 * h0a - p1b)) : ℤ) / (4096 : ℝ) ≤ z := by
    have hz_a : ((2 * h0a - p1b : ℤ) : ℝ) / 4096 ≤ z := by push_cast; linarith [hf.h2h_pz]
    have hm1 : (max 0 (2 * h0a - p1b) : ℤ) / (4096 : ℝ) ≤ z := by
      rcases le_total 0 (2 * h0a - p1b) with hle | hge
      · rw [max_eq_right hle]; exact hz_a
      · rw [max_eq_left hge]; norm_num; exact hf.hz0
    rcases le_total b.z0 (max 0 (2 * h0a - p1b)) with hle | hge
    · rw [max_eq_right hle]; exact hm1
    · rw [max_eq_left hge]; exact hb.hz0
  set z0a := max b.z0 (max 0 (2 * h0a - p1b))
  have h14 : z ≤ (min b.z1 (min h1b (min (4096 - q0b) 1366)) : ℤ) / (4096 : ℝ) := by
    have hz_1366 : z ≤ (1366 : ℤ) / (4096 : ℝ) := by norm_num; linarith [hf.hz3]
    have hz_1q : z ≤ ((4096 - q0b : ℤ) : ℝ) / 4096 := by push_cast; linarith [hf.hzδ, hf.h1qδ]
    have hz_h : z ≤ (h1b : ℝ) / 4096 := hf.hzh.trans h10
    have hm1 : z ≤ (min (4096 - q0b) 1366 : ℤ) / (4096 : ℝ) := by
      rcases le_total (4096 - q0b) 1366 with hle | hge
      · rw [min_eq_left hle]; exact hz_1q
      · rw [min_eq_right hge]; exact hz_1366
    have hm2 : z ≤ (min h1b (min (4096 - q0b) 1366) : ℤ) / (4096 : ℝ) := by
      rcases le_total h1b (min (4096 - q0b) 1366) with hle | hge
      · rw [min_eq_left hle]; exact hz_h
      · rw [min_eq_right hge]; exact hm1
    rcases le_total b.z1 (min h1b (min (4096 - q0b) 1366)) with hle | hge
    · rw [min_eq_left hle]; exact hb.hz1
    · rw [min_eq_right hge]; exact hm2
  set z1a := min b.z1 (min h1b (min (4096 - q0b) 1366))
  have h15 : h ≤ (min h1b (ceilDiv (p1b + z1a) 2) : ℤ) / (4096 : ℝ) := by
    have hc : h ≤ (ceilDiv (p1b + z1a) 2 : ℤ) / (4096 : ℝ) := by
      have ha := int_le_ceilDiv (p1b + z1a) (by norm_num : (0 : ℤ) < 2)
      push_cast at ha; linarith [hf.h2h_pz]
    rcases le_total h1b (ceilDiv (p1b + z1a) 2) with hle | hge
    · rw [min_eq_left hle]; exact h10
    · rw [min_eq_right hge]; exact hc
  set h1c := min h1b (ceilDiv (p1b + z1a) 2)
  have h16 : (max p0c (2 * h0a - z1a) : ℤ) / (4096 : ℝ) ≤ p := by
    have hp' : ((2 * h0a - z1a : ℤ) : ℝ) / 4096 ≤ p := by push_cast; linarith [hf.h2h_pz]
    rcases le_total p0c (2 * h0a - z1a) with hle | hge
    · rw [max_eq_right hle]; exact hp'
    · rw [max_eq_left hge]; exact h12
  set p0d := max p0c (2 * h0a - z1a)
  have h17 : q ≤ (min q1b (4096 - z0a) : ℤ) / (4096 : ℝ) := by
    have hq' : q ≤ ((4096 - z0a : ℤ) : ℝ) / 4096 := by push_cast; linarith [hf.hzδ, hf.h1qδ]
    rcases le_total q1b (4096 - z0a) with hle | hge
    · rw [min_eq_left hle]; exact h8
    · rw [min_eq_right hge]; exact hq'
  set q1c := min q1b (4096 - z0a)
  have h18 : (max h0a z0a : ℤ) / (4096 : ℝ) ≤ h := by
    rcases le_total h0a z0a with hle | hge
    · rw [max_eq_right hle]; exact h13.trans hf.hzh
    · rw [max_eq_left hge]; exact h5
  set h0b := max h0a z0a
  have hnot : ¬ (p0d > p1b ∨ q0b > q1c ∨ h0b > h1c ∨ z0a > z1a) := by
    push Not
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast (by linarith : (p0d : ℝ) ≤ p1b)
    · exact_mod_cast (by linarith : (q0b : ℝ) ≤ q1c)
    · exact_mod_cast (by linarith : (h0b : ℝ) ≤ h1c)
    · exact_mod_cast (by linarith : (z0a : ℝ) ≤ z1a)
  have hp0d_256 : 256 ≤ p0d :=
    (le_max_right b.p0 256).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hp1b_4096 : p1b ≤ 4096 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq0b_256 : 256 ≤ q0b :=
    (le_max_right b.p0 256).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hq1c_4096 : q1c ≤ 4096 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨⟨p0d, p1b, q0b, q1c, h0b, h1c, z0a, z1a⟩, ?_, ⟨h16, h7, h11, h17, h18, h15, h13, h14⟩,
    hp0d_256, hp1b_4096, hq0b_256, hq1c_4096⟩
  unfold clipStep
  dsimp only [p0a, q0a, p1a, q1a, h0a, h1a, p1b, q1b, p0b, hCapMin, h1b, pqLb, q0b, p0c, z0a, z1a, h1c, p0d, q1c, h0b] at hnot ⊢
  rw [ite_eq_right hnot]

lemma clipBox_sound {b : EdgeBox} {p q h w δ z : ℝ}
    (hf : EdgeFeas p q h w δ z) (hb : InBox b p q h z) :
    ∃ b', clipBox b = some b' ∧ InBox b' p q h z ∧ 256 ≤ b'.p0 ∧ b'.p1 ≤ 4096 ∧
      256 ≤ b'.q0 ∧ b'.q1 ≤ 4096 ∧ 0 < b'.h1 ∧ b'.p0 < 4096 ∧ b'.q0 < 4096 := by
  obtain ⟨b1, h1, hb1, _, _, _, _⟩ := clipStep_sound hf hb
  obtain ⟨b2, h2, hb2, _, _, _, _⟩ := clipStep_sound hf hb1
  obtain ⟨b3, h3, hb3, hp0_256, hp1_4096, hq0_256, hq1_4096⟩ := clipStep_sound hf hb2
  have hnot_bad : ¬ (b3.p0 > b3.p1 ∨ b3.q0 > b3.q1 ∨ b3.h0 > b3.h1 ∨ b3.z0 > b3.z1 ∨
      b3.h1 ≤ 0 ∨ b3.p0 ≥ 4096 ∨ b3.q0 ≥ 4096 ∨ 2 * b3.h1 ≤ b3.p0 ∨
      3 * b3.z0 > 4096 ∨ 2 * b3.h0 > 4096 + b3.p1 - b3.q0 ∨
      2 * b3.h0 - b3.p1 > b3.z1 ∨ b3.p0 > b3.q1 ∨
      (4 * b3.h0 > b3.p1 + b3.q1 ∧ 6 * b3.h0 + 4096 > 3 * (b3.p1 + b3.q1))) := by
    rintro (h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | ⟨h'1, h'2⟩)
    · have : (b3.p1 : ℝ) < b3.p0 := by exact_mod_cast h'
      linarith [hb3.hp0, hb3.hp1]
    · have : (b3.q1 : ℝ) < b3.q0 := by exact_mod_cast h'
      linarith [hb3.hq0, hb3.hq1]
    · have : (b3.h1 : ℝ) < b3.h0 := by exact_mod_cast h'
      linarith [hb3.hh0, hb3.hh1]
    · have : (b3.z1 : ℝ) < b3.z0 := by exact_mod_cast h'
      linarith [hb3.hz0, hb3.hz1]
    · have : (b3.h1 : ℝ) ≤ 0 := by exact_mod_cast h'
      linarith [hb3.hh1, hf.hh0]
    · have : (4096 : ℝ) ≤ b3.p0 := by exact_mod_cast h'
      linarith [hb3.hp0, hf.hp1]
    · have : (4096 : ℝ) ≤ b3.q0 := by exact_mod_cast h'
      linarith [hb3.hq0, hf.hq1]
    · have : 2 * (b3.h1 : ℝ) ≤ b3.p0 := by exact_mod_cast h'
      linarith [hb3.hp0, hb3.hh1, hf.h2h_gt_p]
    · have : (4096 : ℝ) < 3 * b3.z0 := by exact_mod_cast h'
      linarith [hb3.hz0, hf.hz3]
    · have : 4096 + (b3.p1 : ℝ) - b3.q0 < 2 * b3.h0 := by exact_mod_cast h'
      linarith [hb3.hp1, hb3.hq0, hb3.hh0, hf.h2h_pq]
    · have : (b3.z1 : ℝ) < 2 * b3.h0 - b3.p1 := by exact_mod_cast h'
      linarith [hb3.hp1, hb3.hh0, hb3.hz1, hf.h2h_pz]
    · have : (b3.q1 : ℝ) < b3.p0 := by exact_mod_cast h'
      linarith [hb3.hp0, hb3.hq1, hf.hq0]
    · have h1r : (b3.p1 : ℝ) + b3.q1 < 4 * b3.h0 := by exact_mod_cast h'1
      have h2r : 3 * ((b3.p1 : ℝ) + b3.q1) < 6 * b3.h0 + 4096 := by exact_mod_cast h'2
      rcases le_total (2 * h) (1 / 3) with hle | hge
      · have := hf.hmin; rw [min_eq_left hle] at this
        linarith [hb3.hp1, hb3.hq1, hb3.hh0]
      · have := hf.hmin; rw [min_eq_right hge] at this
        linarith [hb3.hp1, hb3.hq1, hb3.hh0]
  have hclip : clipBox b = some b3 := by
    unfold clipBox; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]; exact ite_eq_right hnot_bad
  exact ⟨b3, hclip, hb3, hp0_256, hp1_4096, hq0_256, hq1_4096, by omega, by omega, by omega⟩

/-- Evaluates a clipped leaf box; returns `true` iff it closes via sign (`lhs ≤ 0`) or saving. -/
def checkClippedLeaf (b : EdgeBox) : Bool :=
  let (g1p, g88p) := gRangeMax b.p0 b.p1
  let (g1q, g88q) := gRangeMax b.q0 b.q1
  let fp := fLoInt b.p0 b.h1 b.p0
  let fq := fLoInt b.q0 b.h1 b.q0
  let lhs1 := g1p + g1q - fp - fq
  let lhs :=
    if b.h0 > 0 then
      let logProdLo := fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat
      min lhs1 (g88p + g88q - fp - fq + ceilDiv (-3 * logProdLo) 25 + pen88Hi)
    else lhs1
  if lhs ≤ 0 then true
  else
    let dLo := max b.z0 (4096 - b.p1 - b.q1 + 2 * b.h0 - b.z1)
    let onePDHi := max 0 (min (4096 - b.p0 - b.z0) (b.q1 - 2 * b.h0 + b.z1))
    let oneQDHi := max 0 (min (4096 - b.q0 - b.z0) (b.p1 - 2 * b.h0 + b.z1))
    let s0 := divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.q0 - b.h1))
    let s0' := divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.p0 - b.h1))
    let s1 := divPlusLo (max 0 (b.h0 - b.z1)) onePDHi b.h1 (max 0 (4096 - b.p1))
    let s2 := divPlusLo dLo oneQDHi (max 0 (4096 - b.p0)) (max 0 (b.p0 - b.h1))
    let s3 := divPlusLo (max 0 (b.h0 - b.z1)) onePDHi (max 0 (b.p1 - b.h0)) (max 0 (4096 - b.p1))
    let sExtra :=
      if 2 * b.h0 > b.q1 then
        divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1)) +
        divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1)) +
        divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1))
      else 0
    let sTot := s0 + s0' + s1 + s2 + s3 + sExtra
    decide (6 * b.h1 * lhs ≤ 4096 * sTot)

def splitBox (ax : Fin 4) (b : EdgeBox) : EdgeBox × EdgeBox :=
  match ax with
  | ⟨0, _⟩ => let m := (b.p0 + b.p1) / 2; ({ b with p1 := m }, { b with p0 := m })
  | ⟨1, _⟩ => let m := (b.q0 + b.q1) / 2; ({ b with q1 := m }, { b with q0 := m })
  | ⟨2, _⟩ => let m := (b.h0 + b.h1) / 2; ({ b with h1 := m }, { b with h0 := m })
  | ⟨3, _⟩ => let m := (b.z0 + b.z1) / 2; ({ b with z1 := m }, { b with z0 := m })

def splitClipped (ax : Fin 4) (b : EdgeBox) : Option (EdgeBox × EdgeBox) :=
  match clipBox b with
  | none => none
  | some b' => some (splitBox ax b')

/-- Recursive branch-and-bound checker over `EdgeTree`. -/
def checkTree (b : EdgeBox) : EdgeTree → Bool
  | .leaf =>
      match clipBox b with
      | none => true
      | some b' => checkClippedLeaf b'
  | .split ax l r =>
      match clipBox b with
      | none => true
      | some b' =>
          let (bl, br) := splitBox ax b'
          checkTree bl l && checkTree br r

lemma checkClippedLeaf_sound {b : EdgeBox} {p q h w δ z : ℝ}
    (hf : EdgeFeas p q h w δ z) (hb : InBox b p q h z)
    (hp0_ge : 256 ≤ b.p0) (hp1_le : b.p1 ≤ 4096)
    (hq0_ge : 256 ≤ b.q0) (hq1_le : b.q1 ≤ 4096)
    (hh1_pos : 0 < b.h1)
    (hchk : checkClippedLeaf b = true) :
    ScalarGoal p q h δ z := by
  have hp_pos : 0 < p := by linarith [hf.hp0]
  have hq_pos : 0 < q := by linarith [hf.hp0, hf.hq0]
  have hsp0 : 0 < h / p := div_pos hf.hh0 hp_pos
  have hsp1 : h / p ≤ 1 := (div_le_one hp_pos).mpr hf.hhp
  have hsq0 : 0 < h / q := div_pos hf.hh0 hq_pos
  have hsq1 : h / q ≤ 1 := (div_le_one hq_pos).mpr hf.hhq
  have hsp_le : h / p ≤ (b.h1 : ℝ) / b.p0 := by
    have hp0_pos : (0 : ℝ) < b.p0 := by exact_mod_cast (by omega : 0 < b.p0)
    have h1 : h / p ≤ ((b.h1 : ℝ) / 4096) / ((b.p0 : ℝ) / 4096) :=
      div_le_div₀ (by positivity) hb.hh1 (by positivity) hb.hp0
    refine h1.trans_eq ?_; field_simp
  have hsq_le : h / q ≤ (b.h1 : ℝ) / b.q0 := by
    have hq0_pos : (0 : ℝ) < b.q0 := by exact_mod_cast (by omega : 0 < b.q0)
    have h1 : h / q ≤ ((b.h1 : ℝ) / 4096) / ((b.q0 : ℝ) / 4096) :=
      div_le_div₀ (by positivity) hb.hh1 (by positivity) hb.hq0
    refine h1.trans_eq ?_; field_simp
  set g1p := (gRangeMax b.p0 b.p1).1
  set g88p := (gRangeMax b.p0 b.p1).2
  set g1q := (gRangeMax b.q0 b.q1).1
  set g88q := (gRangeMax b.q0 b.q1).2
  set fp := fLoInt b.p0 b.h1 b.p0
  set fq := fLoInt b.q0 b.h1 b.q0
  set lhs1 := g1p + g1q - fp - fq
  set lhs88 := g88p + g88q - fp - fq +
      ceilDiv (-3 * fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) 25 + pen88Hi
  set lhs := if b.h0 > 0 then min lhs1 lhs88 else lhs1
  have hfp : val fp ≤ TwoEnds.Ffn p (h / p) :=
    fLoInt_sound hp0_ge hb.hp0 hf.hp1 hh1_pos (by omega) hsp0 hsp_le hsp1
  have hfq : val fq ≤ TwoEnds.Ffn q (h / q) :=
    fLoInt_sound hq0_ge hb.hq0 hf.hq1 hh1_pos (by omega) hsq0 hsq_le hsq1
  -- Helper proving `ScalarGoal` whenever `val lhs ≤ RHS`
  have hgoal_of_lhs : val lhs ≤
      (TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z) / (6 * h) →
      ScalarGoal p q h δ z := by
    intro hrhs
    have hcase1 : val lhs1 ≤ (TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z) / (6 * h) →
        ScalarGoal p q h δ z := fun hr1 => by
      refine ⟨1, Or.inl rfl, fun xi xj hxi hxj => ?_⟩
      have hgp := (gRangeMax_sound hp0_ge hp1_le hb.hp0 hb.hp1 hf.hp1 hxi).1
      have hgq := (gRangeMax_sound hq0_ge hq1_le hb.hq0 hb.hq1 hf.hq1 hxj).1
      have hlhs_eq : val lhs1 = val g1p + val g1q - val fp - val fq := by
        dsimp only [lhs1]; unfold val; push_cast; ring
      have hpen0 : (1 - (1 : ℝ)) * log ((h / p) * (h / q)) = 0 := by ring
      have hpen1 : 2 * ((1 : ℝ) * log 1 - 1 + 1) = 0 := by simp
      linarith
    by_cases hh0_pos : b.h0 > 0
    · have hlhs_min : lhs = min lhs1 lhs88 := by dsimp only [lhs]; rw [ite_eq_left hh0_pos]
      rcases le_total lhs1 lhs88 with h1le | h88le
      · rw [hlhs_min, min_eq_left h1le] at hrhs
        exact hcase1 hrhs
      · refine ⟨22 / 25, Or.inr rfl, fun xi xj hxi hxj => ?_⟩
        have hgp := (gRangeMax_sound hp0_ge hp1_le hb.hp0 hb.hp1 hf.hp1 hxi).2
        have hgq := (gRangeMax_sound hq0_ge hq1_le hb.hq0 hb.hq1 hf.hq1 hxj).2
        have hp1_pos : 0 < b.p1 := by
          have : (b.p0 : ℝ) ≤ b.p1 := by linarith [hb.hp0, hb.hp1]
          have : b.p0 ≤ b.p1 := by exact_mod_cast this
          omega
        have hq1_pos : 0 < b.q1 := by
          have : (b.q0 : ℝ) ≤ b.q1 := by linarith [hb.hq0, hb.hq1]
          have : b.q0 ≤ b.q1 := by exact_mod_cast this
          omega
        have hprod_ge : ((b.h0 * b.h0 : ℤ) : ℝ) / ((b.p1 * b.q1 : ℤ) : ℝ) ≤ (h / p) * (h / q) := by
          have h1 : (b.h0 : ℝ) / b.p1 ≤ h / p := by
            have ha : ((b.h0 : ℝ) / 4096) / ((b.p1 : ℝ) / 4096) ≤ h / p :=
              div_le_div₀ hf.hh0.le hb.hh0 hp_pos hb.hp1
            refine Eq.trans_le ?_ ha; field_simp
          have h2 : (b.h0 : ℝ) / b.q1 ≤ h / q := by
            have ha : ((b.h0 : ℝ) / 4096) / ((b.q1 : ℝ) / 4096) ≤ h / q :=
              div_le_div₀ hf.hh0.le hb.hh0 hq_pos hb.hq1
            refine Eq.trans_le ?_ ha; field_simp
          have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
          refine Eq.trans_le ?_ hmul; push_cast; ring
        have hfl_prod : val (fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) ≤ log ((h / p) * (h / q)) := by
          have hh0sq : 0 < b.h0 * b.h0 := mul_pos hh0_pos hh0_pos
          have hp1q1 : 0 < b.p1 * b.q1 := mul_pos hp1_pos hq1_pos
          have h1 := (fastLog_sound (by omega : 0 < (b.h0 * b.h0).toNat)
            (by omega : 0 < (b.p1 * b.q1).toNat)).1
          have hc : ((b.h0 * b.h0).toNat : ℝ) / ((b.p1 * b.q1).toNat : ℝ) =
              ((b.h0 * b.h0 : ℤ) : ℝ) / ((b.p1 * b.q1 : ℤ) : ℝ) := by
            rw [← Int.cast_natCast (b.h0 * b.h0).toNat, Int.toNat_of_nonneg (mul_pos hh0_pos hh0_pos).le,
                ← Int.cast_natCast (b.p1 * b.q1).toNat, Int.toNat_of_nonneg (mul_pos hp1_pos hq1_pos).le]
          rw [hc] at h1
          exact h1.trans (Real.log_le_log (by positivity) hprod_ge)
        have hlogterm : -(1 - (22 / 25 : ℝ)) * log ((h / p) * (h / q)) ≤
            val (ceilDiv (-3 * fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) 25) := by
          have h1 := le_val_ceilDiv (-3 * fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) (by norm_num : (0 : ℤ) < 25)
          have h2 : val (-3 * fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) / (25 : ℤ) =
              (-3 / 25 : ℝ) * val (fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) := by
            unfold val; push_cast; ring
          rw [h2] at h1; linarith
        have hpen := pen88Hi_sound
        have hlhs_eq : val lhs = val g88p + val g88q - val fp - val fq +
            val (ceilDiv (-3 * fastLogLo (b.h0 * b.h0).toNat (b.p1 * b.q1).toNat) 25) + val pen88Hi := by
          rw [hlhs_min, min_eq_right h88le]; dsimp only [lhs88]
          unfold val; push_cast; ring
        linarith
    · have hlhs1 : lhs = lhs1 := by dsimp only [lhs]; rw [ite_eq_right hh0_pos]
      rw [hlhs1] at hrhs
      exact hcase1 hrhs
  -- Now prove `val lhs ≤ RHS` from `hchk`!
  unfold checkClippedLeaf at hchk
  dsimp only [g1p, g88p, g1q, g88q, fp, fq, lhs1, lhs88, lhs] at hchk ⊢
  have hRHS_nn : 0 ≤ (TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z) / (6 * h) := by
    have hhz : 0 ≤ h - z := by linarith [hf.hzh]
    have h1p : 0 ≤ 1 - p := by linarith [hf.hp1]
    have h1q : 0 ≤ 1 - q := by linarith [hf.hq1]
    have hph : 0 ≤ p - h := by linarith [hf.hhp]
    have hqh : 0 ≤ q - h := by linarith [hf.hhq]
    have h1 : 0 ≤ TwoEnds.edgeSavingVal p q h δ z := by
      unfold TwoEnds.edgeSavingVal
      have h0 := TwoEnds.divPlus_nonneg hf.hz0 hhz hf.hh0.le hqh
      split_ifs
      · have ha := TwoEnds.divPlus_nonneg hhz hf.h1pδ hf.hh0.le h1p
        have hb' := TwoEnds.divPlus_nonneg hf.hδ0 hf.h1qδ h1p hph
        have hc := TwoEnds.divPlus_nonneg hhz hf.h1pδ hph h1p
        linarith
      · linarith
    have h2 : 0 ≤ TwoEnds.edgeSavingVal q p h δ z := by
      unfold TwoEnds.edgeSavingVal
      have h0 := TwoEnds.divPlus_nonneg hf.hz0 hhz hf.hh0.le hph
      split_ifs
      · have ha := TwoEnds.divPlus_nonneg hhz hf.h1qδ hf.hh0.le h1q
        have hb' := TwoEnds.divPlus_nonneg hf.hδ0 hf.h1pδ h1q hqh
        have hc := TwoEnds.divPlus_nonneg hhz hf.h1qδ hqh h1q
        linarith
      · linarith
    exact div_nonneg (by linarith) (by linarith [hf.hh0])
  by_cases hsign : lhs ≤ 0
  · exact hgoal_of_lhs ((Fixed.val_le.mpr hsign).trans (by rw [Fixed.val_zero]; exact hRHS_nn))
  · rw [ite_eq_right hsign, decide_eq_true_eq] at hchk
    -- Saving branch! Bound every `divPlusLo` term below its corresponding `divPlus` term!
    set dLo := max b.z0 (4096 - b.p1 - b.q1 + 2 * b.h0 - b.z1)
    set onePDHi := max 0 (min (4096 - b.p0 - b.z0) (b.q1 - 2 * b.h0 + b.z1))
    set oneQDHi := max 0 (min (4096 - b.q0 - b.z0) (b.p1 - 2 * b.h0 + b.z1))
    have hdLo_le : (dLo : ℝ) / 4096 ≤ δ := by
      dsimp only [dLo]
      rcases le_total b.z0 (4096 - b.p1 - b.q1 + 2 * b.h0 - b.z1) with hle | hge
      · rw [max_eq_right hle]; push_cast; linarith [hb.hp1, hb.hq1, hb.hh0, hb.hz1, hf.hpqδ]
      · rw [max_eq_left hge]; exact hb.hz0.trans hf.hzδ
    have h1pδ_le : 1 - p - δ ≤ (onePDHi : ℝ) / 4096 := by
      have ha : 1 - p - δ ≤ ((4096 - b.p0 - b.z0 : ℤ) : ℝ) / 4096 := by
        push_cast; linarith [hb.hp0, hb.hz0, hf.hzδ]
      have hb' : 1 - p - δ ≤ ((b.q1 - 2 * b.h0 + b.z1 : ℤ) : ℝ) / 4096 := by
        push_cast; linarith [hb.hq1, hb.hh0, hb.hz1, hf.hpqδ]
      have hmin : 1 - p - δ ≤ (min (4096 - b.p0 - b.z0) (b.q1 - 2 * b.h0 + b.z1) : ℤ) / (4096 : ℝ) := by
        rcases le_total (4096 - b.p0 - b.z0) (b.q1 - 2 * b.h0 + b.z1) with hle | hge
        · rw [min_eq_left hle]; exact ha
        · rw [min_eq_right hge]; exact hb'
      exact hmin.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by norm_num))
    have h1qδ_le : 1 - q - δ ≤ (oneQDHi : ℝ) / 4096 := by
      have ha : 1 - q - δ ≤ ((4096 - b.q0 - b.z0 : ℤ) : ℝ) / 4096 := by
        push_cast; linarith [hb.hq0, hb.hz0, hf.hzδ]
      have hb' : 1 - q - δ ≤ ((b.p1 - 2 * b.h0 + b.z1 : ℤ) : ℝ) / 4096 := by
        push_cast; linarith [hb.hp1, hb.hh0, hb.hz1, hf.hpqδ]
      have hmin : 1 - q - δ ≤ (min (4096 - b.q0 - b.z0) (b.p1 - 2 * b.h0 + b.z1) : ℤ) / (4096 : ℝ) := by
        rcases le_total (4096 - b.q0 - b.z0) (b.p1 - 2 * b.h0 + b.z1) with hle | hge
        · rw [min_eq_left hle]; exact ha
        · rw [min_eq_right hge]; exact hb'
      exact hmin.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by norm_num))
    have hmax0_le : ∀ {k : ℤ} {v : ℝ}, 0 ≤ v → (k : ℝ) / 4096 ≤ v → (max 0 k : ℤ) / (4096 : ℝ) ≤ v := by
      intro k v hv hk
      rcases le_total 0 k with hle | hge
      · rw [max_eq_right hle]; exact hk
      · rw [max_eq_left hge]; norm_num; exact hv
    have hle_max0 : ∀ {k : ℤ} {v : ℝ}, v ≤ (k : ℝ) / 4096 → v ≤ (max 0 k : ℤ) / (4096 : ℝ) := by
      intro k v hk
      exact hk.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by norm_num))
    -- 5 always-active `divPlus` terms (`2*h > p` holds by `hf.h2h_gt_p`!)
    have hs0 : val (divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.q0 - b.h1))) ≤
        TwoEnds.divPlus z (h - z) h (q - h) :=
      divPlusLo_sound hf.hz0 hb.hz0 (by linarith [hf.hzh]) (hle_max0 (by push_cast; linarith [hb.hh1, hb.hz0]))
        hf.hh0.le hb.hh1 (by linarith [hf.hhq]) (hmax0_le (by linarith [hf.hhq]) (by push_cast; linarith [hb.hq0, hb.hh1]))
        (fun _ => hf.hh0)
    have hs0' : val (divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.p0 - b.h1))) ≤
        TwoEnds.divPlus z (h - z) h (p - h) :=
      divPlusLo_sound hf.hz0 hb.hz0 (by linarith [hf.hzh]) (hle_max0 (by push_cast; linarith [hb.hh1, hb.hz0]))
        hf.hh0.le hb.hh1 (by linarith [hf.hhp]) (hmax0_le (by linarith [hf.hhp]) (by push_cast; linarith [hb.hp0, hb.hh1]))
        (fun _ => hf.hh0)
    have hs1 : val (divPlusLo (max 0 (b.h0 - b.z1)) onePDHi b.h1 (max 0 (4096 - b.p1))) ≤
        TwoEnds.divPlus (h - z) (1 - p - δ) h (1 - p) :=
      divPlusLo_sound (by linarith [hf.hzh]) (hmax0_le (by linarith [hf.hzh]) (by push_cast; linarith [hb.hh0, hb.hz1]))
        hf.h1pδ h1pδ_le hf.hh0.le hb.hh1 (by linarith [hf.hp1])
        (hmax0_le (by linarith [hf.hp1]) (by push_cast; linarith [hb.hp1])) (fun _ => hf.hh0)
    have hs2 : val (divPlusLo dLo oneQDHi (max 0 (4096 - b.p0)) (max 0 (b.p0 - b.h1))) ≤
        TwoEnds.divPlus δ (1 - q - δ) (1 - p) (p - h) :=
      divPlusLo_sound hf.hδ0 hdLo_le hf.h1qδ h1qδ_le (by linarith [hf.hp1])
        (hle_max0 (by push_cast; linarith [hb.hp0])) (by linarith [hf.hhp])
        (hmax0_le (by linarith [hf.hhp]) (by push_cast; linarith [hb.hp0, hb.hh1])) (fun _ => by linarith [hf.hp1])
    have hs3 : val (divPlusLo (max 0 (b.h0 - b.z1)) onePDHi (max 0 (b.p1 - b.h0)) (max 0 (4096 - b.p1))) ≤
        TwoEnds.divPlus (h - z) (1 - p - δ) (p - h) (1 - p) :=
      divPlusLo_sound (by linarith [hf.hzh]) (hmax0_le (by linarith [hf.hzh]) (by push_cast; linarith [hb.hh0, hb.hz1]))
        hf.h1pδ h1pδ_le (by linarith [hf.hhp]) (hle_max0 (by push_cast; linarith [hb.hp1, hb.hh0]))
        (by linarith [hf.hp1]) (hmax0_le (by linarith [hf.hp1]) (by push_cast; linarith [hb.hp1]))
        (fun hpos => by
          have hhz : (0 : ℝ) < (max 0 (b.h0 - b.z1) : ℤ) / 4096 := by positivity
          have hhz' : 0 < h - z := lt_of_lt_of_le hhz (hmax0_le (by linarith [hf.hzh]) (by push_cast; linarith [hb.hh0, hb.hz1]))
          linarith [hf.h2h_pz])
    have hsExtra : val (if 2 * b.h0 > b.q1 then
        divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1)) +
        divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1)) +
        divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1)) else 0) ≤
        if 2 * h > q then
          TwoEnds.divPlus (h - z) (1 - q - δ) h (1 - q) +
          TwoEnds.divPlus δ (1 - p - δ) (1 - q) (q - h) +
          TwoEnds.divPlus (h - z) (1 - q - δ) (q - h) (1 - q) else 0 := by
      split_ifs with hq_cond hq_real
      · have ha : val (divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1))) ≤
            TwoEnds.divPlus (h - z) (1 - q - δ) h (1 - q) :=
          divPlusLo_sound (by linarith [hf.hzh])
            (hmax0_le (by linarith [hf.hzh]) (by push_cast; linarith [hb.hh0, hb.hz1]))
            hf.h1qδ h1qδ_le hf.hh0.le hb.hh1 (by linarith [hf.hq1])
            (hmax0_le (by linarith [hf.hq1]) (by push_cast; linarith [hb.hq1])) (fun _ => hf.hh0)
        have hb' : val (divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1))) ≤
            TwoEnds.divPlus δ (1 - p - δ) (1 - q) (q - h) :=
          divPlusLo_sound hf.hδ0 hdLo_le hf.h1pδ h1pδ_le (by linarith [hf.hq1])
            (hle_max0 (by push_cast; linarith [hb.hq0])) (by linarith [hf.hhq])
            (hmax0_le (by linarith [hf.hhq]) (by push_cast; linarith [hb.hq0, hb.hh1])) (fun _ => by linarith [hf.hq1])
        have hc : val (divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1))) ≤
            TwoEnds.divPlus (h - z) (1 - q - δ) (q - h) (1 - q) :=
          divPlusLo_sound (by linarith [hf.hzh])
            (hmax0_le (by linarith [hf.hzh]) (by push_cast; linarith [hb.hh0, hb.hz1]))
            hf.h1qδ h1qδ_le (by linarith [hf.hhq]) (hle_max0 (by push_cast; linarith [hb.hq1, hb.hh0]))
            (by linarith [hf.hq1]) (hmax0_le (by linarith [hf.hq1]) (by push_cast; linarith [hb.hq1]))
            (fun hpos => by
              have hhz : (0 : ℝ) < (max 0 (b.h0 - b.z1) : ℤ) / 4096 := by positivity
              have hhz' : 0 < h - z := lt_of_lt_of_le hhz (hmax0_le (by linarith [hf.hzh]) (by push_cast; linarith [hb.hh0, hb.hz1]))
              linarith [hf.hpqδ, hf.h1pδ])
        have hveq : val (divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1)) +
            divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1)) +
            divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1))) =
            val (divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1))) +
            val (divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1))) +
            val (divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1))) := by
          unfold val; push_cast; ring
        rw [hveq]; linarith
      · exfalso
        have : (b.q1 : ℝ) < 2 * b.h0 := by exact_mod_cast hq_cond
        linarith [hb.hq1, hb.hh0]
      · rw [Fixed.val_zero]
        have hhz : 0 ≤ h - z := by linarith [hf.hzh]
        have h1q : 0 ≤ 1 - q := by linarith [hf.hq1]
        have hqh : 0 ≤ q - h := by linarith [hf.hhq]
        have ha := TwoEnds.divPlus_nonneg hhz hf.h1qδ hf.hh0.le h1q
        have hb' := TwoEnds.divPlus_nonneg hf.hδ0 hf.h1pδ h1q hqh
        have hc := TwoEnds.divPlus_nonneg hhz hf.h1qδ hqh h1q
        linarith
      · rw [Fixed.val_zero]
    set sTot :=
      divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.q0 - b.h1)) +
      divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.p0 - b.h1)) +
      divPlusLo (max 0 (b.h0 - b.z1)) onePDHi b.h1 (max 0 (4096 - b.p1)) +
      divPlusLo dLo oneQDHi (max 0 (4096 - b.p0)) (max 0 (b.p0 - b.h1)) +
      divPlusLo (max 0 (b.h0 - b.z1)) onePDHi (max 0 (b.p1 - b.h0)) (max 0 (4096 - b.p1)) +
      (if 2 * b.h0 > b.q1 then
        divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1)) +
        divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1)) +
        divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1)) else 0)
    have hsTot_le : val sTot ≤ TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z := by
      have hveq : val sTot =
          val (divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.q0 - b.h1))) +
          val (divPlusLo b.z0 (max 0 (b.h1 - b.z0)) b.h1 (max 0 (b.p0 - b.h1))) +
          val (divPlusLo (max 0 (b.h0 - b.z1)) onePDHi b.h1 (max 0 (4096 - b.p1))) +
          val (divPlusLo dLo oneQDHi (max 0 (4096 - b.p0)) (max 0 (b.p0 - b.h1))) +
          val (divPlusLo (max 0 (b.h0 - b.z1)) onePDHi (max 0 (b.p1 - b.h0)) (max 0 (4096 - b.p1))) +
          val (if 2 * b.h0 > b.q1 then
            divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi b.h1 (max 0 (4096 - b.q1)) +
            divPlusLo dLo onePDHi (max 0 (4096 - b.q0)) (max 0 (b.q0 - b.h1)) +
            divPlusLo (max 0 (b.h0 - b.z1)) oneQDHi (max 0 (b.q1 - b.h0)) (max 0 (4096 - b.q1)) else 0) := by
        dsimp only [sTot]; unfold val; push_cast; ring
      rw [hveq]
      unfold TwoEnds.edgeSavingVal
      rw [ite_eq_left hf.h2h_gt_p]
      linarith
    have hchk_r : 6 * (b.h1 : ℝ) * val lhs ≤ 4096 * val sTot := by
      have h1 : ((6 * b.h1 * lhs : ℤ) : ℝ) ≤ ((4096 * sTot : ℤ) : ℝ) := by exact_mod_cast hchk
      push_cast at h1
      unfold val
      have hu : (0 : ℝ) < U := Fixed.unit_pos
      have hmul : (6 * (b.h1 : ℝ) * ((lhs : ℝ) / U)) * U ≤ (4096 * ((sTot : ℝ) / U)) * U := by
        field_simp [hu.ne']; linarith
      exact le_of_mul_le_mul_right hmul hu
    have hlhs_pos : 0 < val lhs := Fixed.val_pos.mpr (lt_of_not_ge hsign)
    have hfin : val lhs ≤ (TwoEnds.edgeSavingVal p q h δ z + TwoEnds.edgeSavingVal q p h δ z) / (6 * h) := by
      rw [le_div_iff₀ (by linarith [hf.hh0])]
      have h1 : val lhs * (6 * h) ≤ val lhs * (6 * ((b.h1 : ℝ) / 4096)) := by
        nlinarith [hb.hh1]
      linarith
    exact hgoal_of_lhs hfin

lemma splitBox_mem (ax : Fin 4) {b : EdgeBox} {p q h z : ℝ} (hb : InBox b p q h z) :
    InBox (splitBox ax b).1 p q h z ∨ InBox (splitBox ax b).2 p q h z := by
  fin_cases ax
  · simp only [splitBox]
    rcases le_total p ((((b.p0 + b.p1) / 2 : ℤ) : ℝ) / 4096) with hle | hge
    · exact Or.inl ⟨hb.hp0, hle, hb.hq0, hb.hq1, hb.hh0, hb.hh1, hb.hz0, hb.hz1⟩
    · exact Or.inr ⟨hge, hb.hp1, hb.hq0, hb.hq1, hb.hh0, hb.hh1, hb.hz0, hb.hz1⟩
  · simp only [splitBox]
    rcases le_total q ((((b.q0 + b.q1) / 2 : ℤ) : ℝ) / 4096) with hle | hge
    · exact Or.inl ⟨hb.hp0, hb.hp1, hb.hq0, hle, hb.hh0, hb.hh1, hb.hz0, hb.hz1⟩
    · exact Or.inr ⟨hb.hp0, hb.hp1, hge, hb.hq1, hb.hh0, hb.hh1, hb.hz0, hb.hz1⟩
  · simp only [splitBox]
    rcases le_total h ((((b.h0 + b.h1) / 2 : ℤ) : ℝ) / 4096) with hle | hge
    · exact Or.inl ⟨hb.hp0, hb.hp1, hb.hq0, hb.hq1, hb.hh0, hle, hb.hz0, hb.hz1⟩
    · exact Or.inr ⟨hb.hp0, hb.hp1, hb.hq0, hb.hq1, hge, hb.hh1, hb.hz0, hb.hz1⟩
  · simp only [splitBox]
    rcases le_total z ((((b.z0 + b.z1) / 2 : ℤ) : ℝ) / 4096) with hle | hge
    · exact Or.inl ⟨hb.hp0, hb.hp1, hb.hq0, hb.hq1, hb.hh0, hb.hh1, hb.hz0, hle⟩
    · exact Or.inr ⟨hb.hp0, hb.hp1, hb.hq0, hb.hq1, hb.hh0, hb.hh1, hge, hb.hz1⟩

lemma boxSound_split (ax : Fin 4) {b bl br : EdgeBox}
    (h : splitClipped ax b = some (bl, br))
    (hL : BoxSound bl) (hR : BoxSound br) : BoxSound b := by
  intro p q h' w δ z hf hb
  obtain ⟨b', hclip, hb', _⟩ := clipBox_sound hf hb
  unfold splitClipped at h
  rw [hclip] at h
  have hsp : splitBox ax b' = (bl, br) := Option.some.inj h
  rcases splitBox_mem ax hb' with hl | hr
  · rw [hsp] at hl; exact hL p q h' w δ z hf hl
  · rw [hsp] at hr; exact hR p q h' w δ z hf hr

lemma checkTree_sound : ∀ {b : EdgeBox} {t : EdgeTree}, checkTree b t = true → BoxSound b
  | b, .leaf, h => by
    intro p q h' w δ z hf hb
    obtain ⟨b', hclip, hb', hp0, hp1, hq0, hq1, hh1, _, _⟩ := clipBox_sound hf hb
    simp only [checkTree, hclip] at h
    exact checkClippedLeaf_sound hf hb' hp0 hp1 hq0 hq1 hh1 h
  | b, .split ax l r, h => by
    intro p q h' w δ z hf hb
    obtain ⟨b', hclip, hb', _⟩ := clipBox_sound hf hb
    simp only [checkTree, hclip, Bool.and_eq_true] at h
    rcases splitBox_mem ax hb' with hl | hr
    · exact checkTree_sound h.1 p q h' w δ z hf hl
    · exact checkTree_sound h.2 p q h' w δ z hf hr

end ClipAndCheck

end EdgeCert
end Lieb
