module

public import LiebMasterReductionLean.RefRowCommon

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace CosetCert

open Fixed EdgeCert

private lemma u_pos_z : (0 : ℤ) < U := Fixed.unit_z
private lemma u_pos_r : (0 : ℝ) < U := Fixed.unit_pos

section RefSoundness

private lemma detshape_anti {y1 y2 : ℝ} (h0 : 0 ≤ y1) (h12 : y1 ≤ y2) (_h1 : y2 ≤ 1) :
    (1 + 3 * y2) * (1 - y2) ^ 3 ≤ (1 + 3 * y1) * (1 - y1) ^ 3 := by
  let g : ℝ → ℝ := fun y => (1 + 3 * y) * (1 - y) ^ 3
  have hdg : ∀ y ∈ Set.Icc y1 y2, HasDerivAt g (-12 * y * (1 - y) ^ 2) y := fun y _ => by
    have h1' : HasDerivAt (fun t => 1 + 3 * t) 3 y := by
      have := ((hasDerivAt_id' y).const_mul 3).const_add 1; convert this using 1; ring
    have h2' : HasDerivAt (fun t => (1 - t) ^ 3) (-3 * (1 - y) ^ 2) y := by
      have := (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).pow 3)
      convert this using 1; simp only [Pi.sub_apply]; ring
    convert h1'.mul h2' using 1; ring
  have hanti : AntitoneOn g (Set.Icc y1 y2) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y hy => (hdg y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hdg y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hdg y (interior_subset hy)).deriv]; have : 0 ≤ y := h0.trans (interior_subset hy).1; nlinarith [sq_nonneg (1 - y)])
  exact hanti ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

set_option maxHeartbeats 2000000 in
private theorem checkRefLeaf_sound {s0 s1 p0 p1 : ℤ} {t : RefTree}
    (ht : checkRefLeaf s0 s1 p0 p1 t = true)
    {s p d V b x : ℝ} (hs0 : val s0 ≤ s) (hs1 : s ≤ val s1) (hp0 : val p0 ≤ p) (hp1 : p ≤ val p1)
    (hcond : RefDiagCond s p d V b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R13Goal s p d b x := by
  unfold checkRefLeaf at ht
  dsimp only at ht
  set top := ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U) + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1
  set pLo := max p0 (max (U + s0 / 3) (max s0 (U + s0 - isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) - 1 - ceilDiv (s1 * s1) (4 * U))))
  set hHi := min p1 top
  have hs1_nn : 0 ≤ s1 := Fixed.val_nonneg.mp (hcond.hs0.trans hs1)
  have ht_le : (2 * s / 3) ^ (3 / 2 : ℝ) ≤ val (isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) := by
    have hsq : ((2 * s / 3) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((ceilDiv (8 * s1 ^ 3) (27 * U) : ℤ) : ℝ) / (U : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hcond.hs0])]; norm_num
      have h1 : (2 * s / 3) ^ 3 ≤ (2 * val s1 / 3) ^ 3 := pow_le_pow_left₀ (by linarith [hcond.hs0]) (by linarith) 3
      have h2 : (2 * val s1 / 3) ^ 3 = ((8 * s1 ^ 3 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) / (U : ℝ) ^ 2 := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne']; ring
      have h3 := int_le_ceilDiv (8 * s1 ^ 3) (by have := u_pos_z; omega : 0 < 27 * U)
      exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right h3 (by positivity)))
    have hnn : 0 ≤ (2 * s / 3) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hcond.hs0]) _
    rw [← Real.sqrt_sq hnn]
    exact sqrt_le_val_isqrtZ_add_one (by unfold ceilDiv; exact Int.ediv_nonneg (by have := u_pos_z; have := pow_nonneg hs1_nn 3; omega) (by have := u_pos_z; omega)) hsq
  have htop_ge : (1 + s / 2) ^ 2 + (2 * s / 3) ^ (3 / 2 : ℝ) ≤ val top := by
    have hmu_le : (1 + s / 2) ^ 2 ≤ val (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U)) := by
      have h1 : (1 + s / 2) ^ 2 ≤ (1 + val s1 / 2) ^ 2 := by nlinarith [hcond.hs0]
      have h2 : (1 + val s1 / 2) ^ 2 = val ((2 * U + s1) * (2 * U + s1)) / ((4 * U : ℤ) : ℝ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne']; ring
      exact h1.trans (h2.le.trans (le_val_ceilDiv _ (by have := u_pos_z; omega)))
    have hveq : val top = val (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U)) + val (isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) := by
      dsimp only [top]; unfold val; push_cast; ring
    linarith
  have hpLo_le : val pLo ≤ p := by
    have h1 : val (U + s0 / 3) ≤ p := by
      have ha : val (s0 / 3) ≤ val s0 / 3 := by simpa using val_floor_div_le s0 (by norm_num : (0 : ℤ) < 3)
      have hveq : val (U + s0 / 3) = 1 + val (s0 / 3) := by rw [← val_U]; unfold val; push_cast; ring
      linarith [hcond.hp_lo1]
    have h2 : val s0 ≤ p := hs0.trans hcond.hp_lo2
    have h3 : val (U + s0 - isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) - 1 - ceilDiv (s1 * s1) (4 * U)) ≤ p := by
      have hs2 : s ^ 2 / 4 ≤ val (ceilDiv (s1 * s1) (4 * U)) := by
        have ha : s ^ 2 / 4 ≤ val s1 ^ 2 / 4 := by nlinarith [hcond.hs0]
        have hb : val s1 ^ 2 / 4 = val (s1 * s1) / ((4 * U : ℤ) : ℝ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
        exact ha.trans (hb.le.trans (le_val_ceilDiv _ (by have := u_pos_z; omega)))
      have hveq : val (U + s0 - isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) - 1 - ceilDiv (s1 * s1) (4 * U)) =
          1 + val s0 - val (isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) - val (ceilDiv (s1 * s1) (4 * U)) := by
        rw [← val_U]; unfold val; push_cast; ring
      linarith [hcond.hp_lo3]
    dsimp only [pLo]
    have hmax4 : ∀ A B C D : ℤ, val A ≤ p → val B ≤ p → val C ≤ p → val D ≤ p → val (max A (max B (max C D))) ≤ p := by
      intro A B C D hA hB hC hD
      rcases le_total A (max B (max C D)) with h | h
      · rw [max_eq_right h]
        rcases le_total B (max C D) with h' | h'
        · rw [max_eq_right h']
          rcases le_total C D with h'' | h''
          · rw [max_eq_right h'']; exact hD
          · rw [max_eq_left h'']; exact hC
        · rw [max_eq_left h']; exact hB
      · rw [max_eq_left h]; exact hA
    exact hmax4 _ _ _ _ hp0 h1 h2 h3
  have hp_le_hHi : p ≤ val hHi := by
    have h2 : p ≤ val top := by
      have hnn : 0 ≤ (2 * s / 3) ^ (3 / 2 : ℝ) * max 0 (3 * (if s = 0 then 0 else V / s ^ 2) - 1) / 4 :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hcond.hs0]) _) (le_max_left _ _)) (by norm_num)
      linarith [hcond.hp_hi, hcond.hV0]
    dsimp only [hHi]
    rcases le_total p1 top with h | h
    · rw [min_eq_left h]; exact hp1
    · rw [min_eq_right h]; exact h2
  split_ifs at ht with hhp
  · exfalso; have := Fixed.val_lt.mpr hhp; linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hs0_pos, hs1_le, hUp, hh24, harg_nn, hy_nn, hy_U, hd_nn, hf_pos, hX_nn, hY_nn, hZ_nn,
      hB_nn, hJ_nn, hb_nn, htop_p, ha1, ha2, ha3, ha4, ha5⟩, hleaf⟩ := ht
    set mu := U + s0 / 2
    set V1 := min U (min (ceilDiv (U * U) s0) (ceilDiv (min (6 * U - s0) (4 * (top - pLo)) * U * U) (s0 * s0)))
    set tri := isqrtZ ((8 * s0 ^ 3) / (27 * U))
    set V2 := ceilDiv ((4 * (top - pLo) + tri) * s1 * s1 * U * U) ((s1 * s1 + 3 * tri * U) * s0 * s0)
    set VZ := min V1 V2
    set arg := ceilDiv (VZ * (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu)) U
    set bZ := max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg)) - U
    set yZ := isqrtZ ((s0 * U) / 6)
    set dZ := ceilDiv ((U + 3 * yZ) * (U - yZ) ^ 3) (U ^ 3)
    set fZ := min U (ceilDiv ((pLo + dZ) * U) (2 * pLo))
    set B0 := rpowHi (5 * U) (-8) 25
    set aZ := rpowHi hHi 6 5
    set lZ := rpowHi hHi 1 5
    set XZ := ceilDiv (aZ * fZ * fZ) (U * U)
    set oZ := min (U / 2) (ceilDiv ((6 * U + s1) * s1) (6 * pLo))
    set YZ := ceilDiv (aZ * oZ * oZ) (U * U)
    set ZZ := min YZ lZ
    set BZ := up (up B0 lZ) (rpowHi fZ 61 125)
    set JZ := up B0 (rpowHi pLo (-11) 250)
    have hs_pos : 0 < s := (Fixed.val_pos.mpr hs0_pos).trans_le hs0
    have hp_pos : 0 < p := by linarith [hcond.hp1]
    have hd_nn_real := hcond.hd0
    have hs1_nn_real := hs_pos.le.trans hs1
    -- 1. Bound v = V / s^2 ≤ val VZ!
    have hv_le_VZ : V / s ^ 2 ≤ val VZ := by
      have hv0 : 0 ≤ V / s ^ 2 := div_nonneg hcond.hV0 (sq_nonneg s)
      have hv1 : V / s ^ 2 ≤ val U := val_U.symm ▸ (div_le_one (sq_pos_of_pos hs_pos)).mpr hcond.hV_hi1
      have hv2 : V / s ^ 2 ≤ val (ceilDiv (U * U) s0) := by
        have h1 : V / s ^ 2 ≤ 1 / s := by rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]; nlinarith [hcond.hV_hi2]
        have h2 : 1 / s ≤ 1 / val s0 := one_div_le_one_div_of_le (Fixed.val_pos.mpr hs0_pos) hs0
        have h3 : 1 / val s0 = val (U * U) / (s0 : ℤ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (s0 : ℝ) ≠ 0 by exact_mod_cast hs0_pos.ne')]
        exact (h1.trans h2).trans (h3.le.trans (le_val_ceilDiv (U * U) hs0_pos))
      have hv3 : V / s ^ 2 ≤ val (ceilDiv (min (6 * U - s0) (4 * (top - pLo)) * U * U) (s0 * s0)) := by
        have h1 : V / s ^ 2 ≤ (6 - val s0) / val s0 ^ 2 := by
          have ha : V / s ^ 2 ≤ (6 - s) / s ^ 2 := div_le_div_of_nonneg_right hcond.hV_hi3 (sq_nonneg s)
          have hs0_r := Fixed.val_pos.mpr hs0_pos
          have hb : (6 - s) / s ^ 2 ≤ (6 - val s0) / val s0 ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (sq_pos_of_pos hs0_r)]
            nlinarith [mul_nonneg (show 0 ≤ s - val s0 by linarith) (show 0 ≤ 6 * (s + val s0) - s * val s0 by nlinarith [hcond.hs1])]
          exact ha.trans hb
        have h2 : V / s ^ 2 ≤ 4 * (val top - val pLo) / val s0 ^ 2 := by
          have hV_le : V ≤ 4 * (val top - val pLo) := by
            have hnn : 0 ≤ (2 * s / 3) ^ (3 / 2 : ℝ) * max 0 (3 * (if s = 0 then 0 else V / s ^ 2) - 1) / 4 :=
              div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hcond.hs0]) _) (le_max_left _ _)) (by norm_num)
            linarith [hcond.hp_hi]
          exact (div_le_div_of_nonneg_right hV_le (sq_nonneg s)).trans
            (div_le_div_of_nonneg_left (by linarith [Fixed.val_le.mpr (show pLo ≤ top by omega)])
              (sq_pos_of_pos (Fixed.val_pos.mpr hs0_pos)) (by nlinarith [Fixed.val_pos.mpr hs0_pos]))
        rcases le_total (6 * U - s0) (4 * (top - pLo)) with hm | hm
        · rw [min_eq_left hm]
          have heq : (6 - val s0) / val s0 ^ 2 = val ((6 * U - s0) * U * U) / ((s0 * s0 : ℤ) : ℝ) := by
            unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (s0 : ℝ) ≠ 0 by exact_mod_cast hs0_pos.ne')]
          exact h1.trans (heq.le.trans (le_val_ceilDiv _ (mul_pos hs0_pos hs0_pos)))
        · rw [min_eq_right hm]
          have heq : 4 * (val top - val pLo) / val s0 ^ 2 = val (4 * (top - pLo) * U * U) / ((s0 * s0 : ℤ) : ℝ) := by
            unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (s0 : ℝ) ≠ 0 by exact_mod_cast hs0_pos.ne')]
          exact h2.trans (heq.le.trans (le_val_ceilDiv _ (mul_pos hs0_pos hs0_pos)))
      have hv_V1 : V / s ^ 2 ≤ val V1 := by
        dsimp only [V1]
        rcases le_total U (min (ceilDiv (U * U) s0) _) with h1 | h1
        · rw [min_eq_left h1]; exact hv1
        · rw [min_eq_right h1]
          rcases le_total (ceilDiv (U * U) s0) _ with h2 | h2
          · rw [min_eq_left h2]; exact hv2
          · rw [min_eq_right h2]; exact hv3
      -- Bound V / s^2 ≤ val V2 via 4*(top - pLo) ≥ v*s^2 + tri*(3v - 1)!
      have hv_V2 : V / s ^ 2 ≤ val V2 := by
        have htri_le : val tri ≤ (2 * s / 3) ^ (3 / 2 : ℝ) := by
          have h1 : (((8 * s0 ^ 3) / (27 * U) : ℤ) : ℝ) / (U : ℝ) ^ 2 ≤ ((2 * s / 3) ^ (3 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast ((2 * s / 3) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by linarith [hcond.hs0])]; norm_num
            have ha : (((8 * s0 ^ 3) / (27 * U) : ℤ) : ℝ) ≤ ((8 * s0 ^ 3 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) :=
              int_floor_div_le (8 * s0 ^ 3) (by have := u_pos_z; omega)
            have hb : ((8 * s0 ^ 3 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) / (U : ℝ) ^ 2 = (2 * val s0 / 3) ^ 3 := by
              unfold val; push_cast; field_simp [Fixed.unit_pos.ne']; ring
            have hc : (2 * val s0 / 3) ^ 3 ≤ (2 * s / 3) ^ 3 :=
              pow_le_pow_left₀ (by linarith [Fixed.val_pos.mpr hs0_pos]) (by linarith) 3
            exact (div_le_div_of_nonneg_right ha (by positivity)).trans (hb.le.trans hc)
          have hnn : 0 ≤ (2 * s / 3) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hcond.hs0]) _
          rw [← Real.sqrt_sq hnn]
          exact val_isqrtZ_le_sqrt (Int.ediv_nonneg (by positivity) (by have := u_pos_z; omega)) h1
        have htri_nn : 0 ≤ val tri := Fixed.val_nonneg.mpr (isqrtZ_nonneg _)
        have hphi := hcond.hp_hi
        rw [ite_eq_right hs_pos.ne'] at hphi
        set vr := V / s ^ 2
        have hmax_ge : val tri * (3 * vr - 1) ≤ (2 * s / 3) ^ (3 / 2 : ℝ) * max 0 (3 * vr - 1) := by
          rcases le_total 0 (3 * vr - 1) with hpos | hneg
          · rw [max_eq_right hpos]; exact mul_le_mul_of_nonneg_right htri_le hpos
          · rw [max_eq_left hneg, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos htri_nn hneg
        have hV_eq : V = vr * s ^ 2 := by dsimp only [vr]; field_simp [hs_pos.ne']
        have hineq1 : vr * (s ^ 2 + 3 * val tri) ≤ 4 * (val top - val pLo) + val tri := by linarith
        have hs0_r : 0 < val s0 := Fixed.val_pos.mpr hs0_pos
        have hs1_r : 0 < val s1 := hs0_r.trans_le (hs0.trans hs1)
        have hden_lb : (val s1 ^ 2 + 3 * val tri) * (val s0 ^ 2 / val s1 ^ 2) ≤ s ^ 2 + 3 * val tri := by
          have h1 : val s0 ^ 2 ≤ s ^ 2 := by nlinarith
          have h2 : val s0 ^ 2 / val s1 ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs1_r)).mpr (by nlinarith)
          have h3 : (val s1 ^ 2 + 3 * val tri) * (val s0 ^ 2 / val s1 ^ 2) =
              val s0 ^ 2 + 3 * val tri * (val s0 ^ 2 / val s1 ^ 2) := by field_simp [hs1_r.ne']
          rw [h3]; nlinarith
        have hden_pos : 0 < (val s1 ^ 2 + 3 * val tri) * (val s0 ^ 2 / val s1 ^ 2) := by positivity
        have hineq2 : vr ≤ (4 * (val top - val pLo) + val tri) * val s1 ^ 2 / ((val s1 ^ 2 + 3 * val tri) * val s0 ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : vr * ((val s1 ^ 2 + 3 * val tri) * (val s0 ^ 2 / val s1 ^ 2)) ≤ 4 * (val top - val pLo) + val tri :=
            (mul_le_mul_of_nonneg_left hden_lb hv0).trans hineq1
          have := mul_le_mul_of_nonneg_right hmul (sq_pos_of_pos hs1_r).le
          field_simp [hs1_r.ne'] at this; linarith
        have hden_z_pos : 0 < (s1 * s1 + 3 * tri * U) * s0 * s0 := by
          have hs1_pos : 0 < s1 := Fixed.val_pos.mp hs1_r
          have htr0 : 0 ≤ tri := isqrtZ_nonneg _
          have := u_pos_z
          positivity
        have hveq : (4 * (val top - val pLo) + val tri) * val s1 ^ 2 / ((val s1 ^ 2 + 3 * val tri) * val s0 ^ 2) =
            val ((4 * (top - pLo) + tri) * s1 * s1 * U * U) / (((s1 * s1 + 3 * tri * U) * s0 * s0 : ℤ) : ℝ) := by
          unfold val; push_cast
          have hne1 : ((s1 : ℝ) * s1 + 3 * tri * U) * s0 * s0 ≠ 0 := by exact_mod_cast hden_z_pos.ne'
          have hne2 : ((s1 : ℝ) / U) ^ 2 + 3 * (tri / U) ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs1_r) (mul_nonneg (by norm_num) htri_nn))
          have hne3 : ((s0 : ℝ) / U) ^ 2 ≠ 0 := (sq_pos_of_pos hs0_r).ne'
          field_simp [Fixed.unit_pos.ne', hne1, hne2, hne3]
        exact hineq2.trans (hveq.le.trans (le_val_ceilDiv _ hden_z_pos))
      dsimp only [VZ]
      rcases le_total V1 V2 with hm | hm
      · rw [min_eq_left hm]; exact hv_V1
      · rw [min_eq_right hm]; exact hv_V2
    -- 2. Bound b ≥ val bZ
    have hb_ge : val bZ ≤ b := by
      have hb1 : val (isqrtZ ((U + s0) * U)) ≤ 1 + b := by
        have h1 : (((U + s0) * U : ℤ) : ℝ) / (U : ℝ) ^ 2 ≤ 1 + s := by
          have heq : (((U + s0) * U : ℤ) : ℝ) / (U : ℝ) ^ 2 = 1 + val s0 := by
            unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
          linarith
        exact (val_isqrtZ_le_sqrt (by have := u_pos_z; nlinarith) h1).trans hcond.hb_ge1
      have hb2 : val (dn mu (expNegLo arg)) ≤ 1 + b := by
        have hmu_le : val mu ≤ 1 + s / 2 := by
          have h1 : val (s0 / 2) ≤ val s0 / 2 := by simpa using val_floor_div_le s0 (by norm_num : (0 : ℤ) < 2)
          have hveq : val mu = 1 + val (s0 / 2) := by dsimp only [mu]; rw [← val_U]; unfold val; push_cast; ring
          linarith
        have hmu_ge1 : 1 ≤ val mu := by
          have hnn : 0 ≤ s0 / 2 := Int.ediv_nonneg hs0_pos.le (by norm_num)
          have hveq : val mu = 1 + val (s0 / 2) := by dsimp only [mu]; rw [← val_U]; unfold val; push_cast; ring
          linarith [Fixed.val_nonneg.mpr hnn]
        have hv0 : 0 ≤ V / s ^ 2 := div_nonneg hcond.hV0 (sq_nonneg s)
        have hv1 : V / s ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs_pos)).mpr hcond.hV_hi1
        have hmu_pos : 0 < mu := by dsimp only [mu]; have := u_pos_z; omega
        have hterm_le : log (val mu) - (val mu - 1) / val mu ≤
            val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) := by
          have hfl := (fastLog_val_sound hmu_pos).2
          have hinv : 1 / val mu ≤ val (ceilDiv (U * U) mu) := by
            have heq : 1 / val mu = val (U * U) / (mu : ℤ) := by
              unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (mu : ℝ) ≠ 0 by exact_mod_cast hmu_pos.ne')]
            exact heq.le.trans (le_val_ceilDiv (U * U) hmu_pos)
          have hsub_eq : (val mu - 1) / val mu = 1 - 1 / val mu := by field_simp [(by linarith : val mu ≠ 0)]
          have hveq : val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) =
              val (fastLogHi mu.toNat U.toNat) - 1 + val (ceilDiv (U * U) mu) := by
            rw [← val_U]; unfold val; push_cast; ring
          linarith
        have harg_ge : (V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu) ≤ val arg := by
          have h1 : (V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu) ≤
              val VZ * val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) :=
            mul_le_mul hv_le_VZ hterm_le (log_sub_one_sub_inv_nonneg hmu_ge1) (hv0.trans hv_le_VZ)
          have h2 : val VZ * val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) =
              val (VZ * (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu)) / (U : ℤ) := by
            unfold val; push_cast; ring
          exact h1.trans (h2.le.trans (le_val_ceilDiv _ Fixed.unit_z))
        have hexp_le : val (expNegLo arg) ≤ exp (-(V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu)) :=
          (expNeg_sound harg_nn).1.trans (Real.exp_le_exp.mpr (by linarith))
        have hexp_nn : 0 ≤ val (expNegLo arg) := by
          have h0 := expLo_nonneg (-arg); unfold expLo at h0
          rw [ite_eq_left (by omega), neg_neg] at h0; exact Fixed.val_nonneg.mpr h0
        calc val (dn mu (expNegLo arg))
            ≤ val mu * val (expNegLo arg) := val_dn_le _ _
          _ ≤ val mu * exp (-(V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu)) :=
              mul_le_mul_of_nonneg_left hexp_le (by linarith)
          _ ≤ (1 + s / 2) * exp (-(V / s ^ 2) * (log (1 + s / 2) - (1 + s / 2 - 1) / (1 + s / 2))) :=
              mu_exp_mono hv0 hv1 hmu_ge1 hmu_le
          _ ≤ 1 + b := hcond.hb_ge2 hs_pos
      have hveq : val bZ = val (max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg))) - 1 := by
        dsimp only [bZ]; rw [← val_U]; unfold val; push_cast; ring
      have hmax : val (max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg))) ≤ 1 + b := by
        rcases le_total (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg)) with h | h
        · rw [max_eq_right h]; exact hb2
        · rw [max_eq_left h]; exact hb1
      linarith
    -- 3. Bound d ≤ val dZ, f ≤ val fZ, X, Y, Z, B, J!
    have hd_le_dZ : d ≤ val dZ := by
      have hy_le : val yZ ≤ Real.sqrt (s / 6) := by
        refine val_isqrtZ_le_sqrt (Int.ediv_nonneg (by have := u_pos_z; nlinarith) (by norm_num)) ?_
        have h1 : (((s0 * U) / 6 : ℤ) : ℝ) ≤ ((s0 * U : ℤ) : ℝ) / (6 : ℤ) := int_floor_div_le _ (by norm_num)
        have h2 : ((s0 * U : ℤ) : ℝ) / ((6 : ℤ) : ℝ) / (U : ℝ) ^ 2 = val s0 / 6 := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (by linarith)
      have hrt_le1 : Real.sqrt (s / 6) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith [hcond.hs1]
      have hshape := hcond.hd_shape.trans (detshape_anti (Fixed.val_nonneg.mpr hy_nn) hy_le hrt_le1)
      have hveq : (1 + 3 * val yZ) * (1 - val yZ) ^ 3 = val ((U + 3 * yZ) * (U - yZ) ^ 3) / ((U ^ 3 : ℤ) : ℝ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      exact hshape.trans (hveq.le.trans (le_val_ceilDiv _ (pow_pos Fixed.unit_z 3)))
    have hf_le : (p + d) / (2 * p) ≤ val fZ := by
      have h1 : (p + d) / (2 * p) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith [hcond.hd_hi1, hcond.hs0, hcond.hp1]
      have h2 : (p + d) / (2 * p) ≤ val (ceilDiv ((pLo + dZ) * U) (2 * pLo)) := by
        have ha : (p + d) / (2 * p) = 1 / 2 + d / (2 * p) := by field_simp [hp_pos.ne']
        have hb : 1 / 2 + d / (2 * p) ≤ 1 / 2 + val dZ / (2 * val pLo) := by
          exact add_le_add le_rfl (div_le_div₀ (Fixed.val_nonneg.mpr hd_nn) hd_le_dZ (by linarith [Fixed.val_pos.mpr (by omega : 0 < pLo)]) (by linarith))
        have hc : 1 / 2 + val dZ / (2 * val pLo) = val ((pLo + dZ) * U) / ((2 * pLo : ℤ) : ℝ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (pLo : ℝ) ≠ 0 by exact_mod_cast (show 0 < pLo by omega).ne')]
        exact (ha.le.trans hb).trans (hc.le.trans (le_val_ceilDiv _ (by omega)))
      dsimp only [fZ]
      rcases le_total U (ceilDiv ((pLo + dZ) * U) (2 * pLo)) with h | h
      · rw [min_eq_left h, val_U]; exact h1
      · rw [min_eq_right h]; exact h2
    have ha_le : p ^ (6 / 5 : ℝ) ≤ val aZ :=
      (Real.rpow_le_rpow hp_pos.le hp_le_hHi (by norm_num)).trans
        (by simpa using rpowHi_sound (by omega : 0 < hHi) (by norm_num : (0 : ℤ) < 5) ha2)
    have hl_le : p ^ (1 / 5 : ℝ) ≤ val lZ :=
      (Real.rpow_le_rpow hp_pos.le hp_le_hHi (by norm_num)).trans
        (by simpa using rpowHi_sound (by omega : 0 < hHi) (by norm_num : (0 : ℤ) < 5) ha3)
    have hX_le : ((p + d) / (2 * p)) ^ 2 * p ^ (6 / 5 : ℝ) ≤ val XZ := by
      have h1 : ((p + d) / (2 * p)) ^ 2 * p ^ (6 / 5 : ℝ) ≤ val aZ * val fZ ^ 2 := by
        have hf_nn' : 0 ≤ (p + d) / (2 * p) := div_nonneg (by linarith [hcond.hd0]) (by linarith)
        have hsq := pow_le_pow_left₀ hf_nn' hf_le 2
        linarith only [mul_le_mul ha_le hsq (sq_nonneg _) (Real.rpow_nonneg hp_pos.le (6 / 5 : ℝ) |>.trans ha_le)]
      have h2 : val aZ * val fZ ^ 2 = val (aZ * fZ * fZ) / ((U * U : ℤ) : ℝ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      exact h1.trans (h2.le.trans (le_val_ceilDiv _ (mul_pos Fixed.unit_z Fixed.unit_z)))
    have ho_le : min (1 / 2) ((s + s ^ 2 / 6) / p) ≤ val oZ := by
      have h1 : (1 / 2 : ℝ) ≤ val (U / 2) := by unfold val; norm_num [U, Fixed.unit]
      have h2 : (s + s ^ 2 / 6) / p ≤ val (ceilDiv ((6 * U + s1) * s1) (6 * pLo)) := by
        have ha : (s + s ^ 2 / 6) / p ≤ (val s1 + val s1 ^ 2 / 6) / val pLo :=
          div_le_div₀ (by positivity) (by nlinarith [hcond.hs0]) (Fixed.val_pos.mpr (by omega)) hpLo_le
        have hb : (val s1 + val s1 ^ 2 / 6) / val pLo = val ((6 * U + s1) * s1) / ((6 * pLo : ℤ) : ℝ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (pLo : ℝ) ≠ 0 by exact_mod_cast (show 0 < pLo by omega).ne')]
        exact ha.trans (hb.le.trans (le_val_ceilDiv _ (by omega)))
      dsimp only [oZ]
      rcases le_total (U / 2) (ceilDiv ((6 * U + s1) * s1) (6 * pLo)) with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans h1
      · rw [min_eq_right h]; exact (min_le_right _ _).trans h2
    have ho_nn : 0 ≤ min (1 / 2) ((s + s ^ 2 / 6) / p) := le_min (by norm_num) (by positivity)
    have hY_le : min (1 / 2) ((s + s ^ 2 / 6) / p) ^ 2 * p ^ (6 / 5 : ℝ) ≤ val YZ := by
      have h1 : min (1 / 2) ((s + s ^ 2 / 6) / p) ^ 2 * p ^ (6 / 5 : ℝ) ≤ val aZ * val oZ ^ 2 := by
        have hsq := pow_le_pow_left₀ ho_nn ho_le 2
        linarith only [mul_le_mul ha_le hsq (sq_nonneg _) (Real.rpow_nonneg hp_pos.le (6 / 5 : ℝ) |>.trans ha_le)]
      have h2 : val aZ * val oZ ^ 2 = val (aZ * oZ * oZ) / ((U * U : ℤ) : ℝ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      exact h1.trans (h2.le.trans (le_val_ceilDiv _ (mul_pos Fixed.unit_z Fixed.unit_z)))
    have hZ_le : min (min (1 / 2) ((s + s ^ 2 / 6) / p) ^ 2 * p ^ (6 / 5 : ℝ)) (p ^ (1 / 5 : ℝ)) ≤ val ZZ := by
      dsimp only [ZZ]
      rcases le_total YZ lZ with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans hY_le
      · rw [min_eq_right h]; exact (min_le_right _ _).trans hl_le
    have hB0_le : (5 : ℝ) ^ (-8 / 25 : ℝ) ≤ val B0 := by
      have h5 : val (5 * U) = 5 := by rw [show val (5 * U) = 5 * val U by unfold val; push_cast; ring, val_U, mul_one]
      have h := rpowHi_sound (by have := u_pos_z; omega : 0 < 5 * U) (by norm_num : (0 : ℤ) < 25) ha1
      rw [h5] at h; simpa using h
    have hB_le : (5 : ℝ) ^ (-8 / 25 : ℝ) * p ^ (1 / 5 : ℝ) * ((p + d) / (2 * p)) ^ (61 / 125 : ℝ) ≤ val BZ := by
      have h12 := (mul_le_mul hB0_le hl_le (by positivity) (le_trans (by positivity) hB0_le)).trans (le_val_up _ _)
      have hf_nn' : 0 ≤ (p + d) / (2 * p) := div_nonneg (by linarith [hcond.hd0]) (by linarith)
      have h3 : ((p + d) / (2 * p)) ^ (61 / 125 : ℝ) ≤ val (rpowHi fZ 61 125) :=
        (Real.rpow_le_rpow hf_nn' hf_le (by norm_num)).trans
          (by simpa using rpowHi_sound hf_pos (by norm_num : (0 : ℤ) < 125) ha4)
      exact (mul_le_mul h12 h3 (by positivity) (le_trans (by positivity) h12)).trans (le_val_up _ _)
    have hJ_le : (5 : ℝ) ^ (-8 / 25 : ℝ) * p ^ (-11 / 250 : ℝ) ≤ val JZ := by
      have h2 : p ^ (-11 / 250 : ℝ) ≤ val (rpowHi pLo (-11) 250) :=
        (Real.rpow_le_rpow_of_nonpos (Fixed.val_pos.mpr (by omega)) hpLo_le (by norm_num)).trans
          (by simpa using rpowHi_sound (by omega : 0 < pLo) (by norm_num : (0 : ℤ) < 250) ha5)
      exact (mul_le_mul hB0_le h2 (by positivity) (le_trans (by positivity) hB0_le)).trans (le_val_up _ _)
    exact checkRefLeafCommon_sound hleaf (by positivity) (by positivity)
      (le_min (by positivity) (by positivity)) (by positivity) (by positivity)
      (div_nonneg (by linarith [hcond.hd0]) (by linarith)) hcond.hb0
      hX_le hY_le hZ_le hB_le hJ_le hf_le hb_ge hX_nn hY_nn hZ_nn hB_nn hJ_nn hf_pos.le hx hbr

theorem checkRefTree_sound {s0 s1 p0 p1 : ℤ} {t : RefTree}
    (ht : checkRefTree s0 s1 p0 p1 t = true)
    {s p d V b x : ℝ} (hs0 : val s0 ≤ s) (hs1 : s ≤ val s1) (hp0 : val p0 ≤ p) (hp1 : p ≤ val p1)
    (hcond : RefDiagCond s p d V b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R13Goal s p d b x := by
  induction t generalizing s0 s1 p0 p1 with
  | splitS mid l r ihl ihr =>
    simp only [checkRefTree, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases le_total s (val mid) with hle | hge
    · exact ihl ht.1.2 hs0 hle hp0 hp1
    · exact ihr ht.2 hge hs1 hp0 hp1
  | splitP mid l r ihl ihr =>
    simp only [checkRefTree, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases le_total p (val mid) with hle | hge
    · exact ihl ht.1.2 hs0 hs1 hp0 hle
    · exact ihr ht.2 hs0 hs1 hge hp1
  | empty | easy | segs _ _ =>
    exact checkRefLeaf_sound (by simpa only [checkRefTree] using ht) hs0 hs1 hp0 hp1 hcond hx hbr

end RefSoundness

end CosetCert
end Lieb
