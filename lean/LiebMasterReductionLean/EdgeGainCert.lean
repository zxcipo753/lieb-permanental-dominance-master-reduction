module

public import LiebMasterReductionLean.EdgeGainData
public import LiebMasterReductionLean.EdgeEntropyRow
public import LiebMasterReductionLean.Gain

/-!
# Soundness of the 1D gain, convex envelope, and bin trees for Lemma 6.1

Verifies `zGridList`/`zGridTree`, `xCellList`, `v1Tree`/`v88Tree`, `edgeGTree`,
and `edgePsiTree` directly in the kernel (`decide +kernel`), proving:
- `cold_gain`: `radius x ≤ 1/3 → log (1 + radius x ^ 2) ≤ 2 * gain x`
- `gScore_le_GTree`: `G_1(p, x) ≤ (edgeGTree.rangeMax a b).1`, `G_{22/25}(p, x) ≤ (edgeGTree.rangeMax a b).2`
- `gScore_le_zero_of_le_inv16`: `0 < p ≤ 1/16 → G_1(p, x) ≤ 0`
- `gScore_le_Ffn_of_small_share`: `s ≤ 1/2 → G_1(p, x) ≤ F(p, s)`
- `psi_mono`, `psi_ge_edgePsiTree`, `Ffn_mono_p`, `Ffn_anti_s`, `Ffn_nonneg`
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical Topology

namespace Lieb
namespace EdgeCert

open Fixed

private lemma u_pos_z : (0 : ℤ) < U := Fixed.unit_z
private lemma u_pos_r : (0 : ℝ) < U := Fixed.unit_pos

/-- Scalar row score `G_l(p, x) = l * log (radius x) + (H(p) / 2 - gain x) / p`. -/
def gScore (l p x : ℝ) : ℝ :=
  l * log (Balance.radius x) + (TwoEnds.binH p / 2 - TwoEnds.gain x) / p

/-- Grid point `p_j = (256 + 16 * j) / 4096` (`j ∈ {0..240}`). -/
def pGrid (j : ℕ) : ℝ := ((256 + 16 * j : ℕ) : ℝ) / 4096

/-- Piecewise-linear interpolation of a `VTree` on bin `b` (`p ∈ [pGrid b, pGrid (b + 1)]`). -/
def vInterp (V : VTree) (b : ℕ) (p : ℝ) : ℝ :=
  let t := (p - pGrid b) * 256
  (1 - t) * val (V.get b) + t * val (V.get (b + 1))

section TailGridCert

/-- Monotonicity and midpoint-rule validity checker for `zGridList`. -/
def checkZList : List (ℤ × ℤ) → Bool
  | [] => false
  | [(z, t)] => decide (0 < z ∧ t ≤ 0)
  | (z0, t0) :: (z1, t1) :: rest =>
      let midHi := (z0 + z1 + 1) / 2
      decide (U ≤ z0 ∧ z0 < z1 ∧ z1 ≤ 16 * U ∧
        t0 ≤ t1 + ((z1 - z0) * expNegLo midHi) / midHi) &&
      checkZList ((z1, t1) :: rest)

lemma ZTree.get_mem_toList (t : ZTree) (i : ℕ) : t.get i ∈ t.toList := by
  induction t with
  | leaf z tv => simp [ZTree.get, ZTree.toList]
  | node m l r ihl ihr =>
    simp only [ZTree.get, ZTree.toList, List.mem_append]
    split_ifs
    · exact Or.inl ihl
    · exact Or.inr ihr

lemma kernel_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tilt.kernel b ≤ Tilt.kernel a := by
  unfold Tilt.kernel
  have hb : 0 < b := lt_of_lt_of_le ha hab
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) ha hab

lemma midpoint_int_step {z0 z1 t0 t1 : ℤ} (hz0 : 0 < z0) (h01 : z0 < z1)
    (ht1 : val t1 ≤ Tilt.tail (val z1))
    (hstep : t0 ≤ t1 + ((z1 - z0) * expNegLo ((z0 + z1 + 1) / 2)) / ((z0 + z1 + 1) / 2)) :
    val t0 ≤ Tilt.tail (val z0) := by
  set mHi : ℤ := (z0 + z1 + 1) / 2
  have hmHi_pos : 0 < mHi := by dsimp only [mHi]; omega
  have hmHi_r : (0 : ℝ) < mHi := by exact_mod_cast hmHi_pos
  have hu : (0 : ℝ) < U := Fixed.unit_pos
  have hz0_r : 0 < val z0 := Fixed.val_pos.mpr hz0
  have hz01_r : val z0 ≤ val z1 := Fixed.val_le.mpr h01.le
  have hm_pos : 0 < (val z0 + val z1) / 2 := by linarith
  have hm_le : (val z0 + val z1) / 2 ≤ val mHi := by
    have h1 : val (z0 + z1) / (2 : ℤ) ≤ val (ceilDiv (z0 + z1) 2) :=
      le_val_ceilDiv (z0 + z1) (by norm_num : (0 : ℤ) < 2)
    have h2 : ceilDiv (z0 + z1) 2 = mHi := by unfold ceilDiv; dsimp only [mHi]; omega
    rw [h2] at h1
    refine Eq.trans_le ?_ h1
    unfold val; push_cast; ring
  have hexp : val (expNegLo mHi) ≤ exp (-val mHi) := (expNeg_sound hmHi_pos.le).1
  have hker : Tilt.kernel (val mHi) ≤ Tilt.kernel ((val z0 + val z1) / 2) :=
    kernel_anti hm_pos hm_le
  have hdiv : val (((z1 - z0) * expNegLo mHi) / mHi) ≤
      (val z1 - val z0) * Tilt.kernel (val mHi) := by
    have h1 : val (((z1 - z0) * expNegLo mHi) / mHi) ≤ val ((z1 - z0) * expNegLo mHi) / mHi :=
      val_floor_div_le _ hmHi_pos
    have h2 : val ((z1 - z0) * expNegLo mHi) / mHi =
        (val z1 - val z0) * val (expNegLo mHi) / val mHi := by
      unfold val; push_cast; field_simp [hu.ne', hmHi_r.ne']
    have h3 : (val z1 - val z0) * val (expNegLo mHi) / val mHi ≤
        (val z1 - val z0) * exp (-val mHi) / val mHi := by
      have hm_val_pos : 0 < val mHi := Fixed.val_pos.mpr hmHi_pos
      have hdz : 0 ≤ val z1 - val z0 := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hdz) hm_val_pos.le
    refine h1.trans (h2.trans_le (h3.trans_eq ?_))
    unfold Tilt.kernel; ring
  have hbase := tail_step_lower hz0_r hz01_r
  have hdz_nn : 0 ≤ val z1 - val z0 := by linarith
  have hterm : val (((z1 - z0) * expNegLo mHi) / mHi) ≤
      (val z1 - val z0) * Tilt.kernel ((val z0 + val z1) / 2) :=
    hdiv.trans (mul_le_mul_of_nonneg_left hker hdz_nn)
  have ht0_le : val t0 ≤ val t1 + val (((z1 - z0) * expNegLo mHi) / mHi) := by
    have h := Fixed.val_le.mpr hstep
    refine h.trans_eq ?_
    unfold val; push_cast; ring
  linarith

lemma checkZList_sound : ∀ {L : List (ℤ × ℤ)}, checkZList L = true →
    ∀ p ∈ L, 0 < p.1 ∧ val p.2 ≤ Tilt.tail (val p.1)
  | [], h => by simp [checkZList] at h
  | [(z, t)], h => by
    simp only [checkZList, decide_eq_true_eq] at h
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨h.1, (Fixed.val_le.mpr h.2).trans (by rw [Fixed.val_zero]; exact tail_nonneg (Fixed.val_pos.mpr h.1))⟩
  | (z0, t0) :: (z1, t1) :: rest, h => by
    simp only [checkZList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := checkZList_sound h.2
    have h1 := ih (z1, t1) (by simp)
    have hz0 : 0 < z0 := lt_of_lt_of_le Fixed.unit_z h.1.1
    have h0 : val t0 ≤ Tilt.tail (val z0) :=
      midpoint_int_step hz0 h.1.2.1 h1.2 h.1.2.2.2
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hz0, h0⟩
    · exact ih p hmem

theorem zGrid_cert :
    checkZList zGridList = true ∧
    (zGridTree.toList == zGridList) = true ∧
    ((zGridTree.get 0).1 == U) = true := by
  decide +kernel

lemma zGridTree_get_sound (i : ℕ) :
    0 < (zGridTree.get i).1 ∧ val (zGridTree.get i).2 ≤ Tilt.tail (val (zGridTree.get i).1) := by
  have hmem : zGridTree.get i ∈ zGridList := by
    have heq : zGridTree.toList = zGridList := beq_iff_eq.mp zGrid_cert.2.1
    rw [← heq]
    exact zGridTree.get_mem_toList i
  exact checkZList_sound zGrid_cert.1 _ hmem

lemma tail1_lb : val (zGridTree.get 0).2 ≤ Tilt.tail 1 := by
  have h := (zGridTree_get_sound 0).2
  have h0 : (zGridTree.get 0).1 = U := beq_iff_eq.mp zGrid_cert.2.2
  rwa [h0, val_U] at h

/-- Integer lower bound for `Tilt.tail (val bHi)` (`bHi > 0`), using exact unit series
for `bHi ≤ U` and a single `zGridTree` lookup + midpoint step for `bHi > U`. -/
def tailLbInt (bHi : ℤ) (zIdx : ℕ) : ℤ :=
  if bHi ≤ U then
    let t0 := (zGridTree.get 0).2
    let p1l := bHi; let p1h := bHi
    let p2l := dn p1l bHi; let p2h := up p1h bHi
    let p3l := dn p2l bHi; let p3h := up p2h bHi
    let p4l := dn p3l bHi; let p4h := up p3h bHi
    let p5l := dn p4l bHi; let p5h := up p4h bHi
    let p6l := dn p5l bHi; let p6h := up p5h bHi
    let p7l := dn p6l bHi; let p7h := up p6h bHi
    let p8l := dn p7l bHi; let p8h := up p7h bHi
    let p9l := dn p8l bHi
    t0 - fastLogHi bHi.toNat U.toNat
      - ceilDiv (U - p1l) 1 + (U - p2h) / 4
      - ceilDiv (U - p3l) 18 + (U - p4h) / 96
      - ceilDiv (U - p5l) 600 + (U - p6h) / 4320
      - ceilDiv (U - p7l) 35280 + (U - p8h) / 322560
      - ceilDiv (U - p9l) 3265920
  else
    let (zk, tk) := zGridTree.get zIdx
    let dz := zk - bHi
    if dz == 0 then tk
    else
      let midHi := (bHi + zk + 1) / 2
      tk + (dz * expNegLo midHi) / midHi

lemma tailLbInt_sound {b : ℝ} {bHi : ℤ} {zIdx : ℕ}
    (hb : 0 < b) (hbHi : 0 < bHi) (hle : b ≤ val bHi)
    (hz : U < bHi → bHi ≤ (zGridTree.get zIdx).1) :
    val (tailLbInt bHi zIdx) ≤ Tilt.tail b := by
  refine le_trans ?_ (tail_anti hb hle)
  unfold tailLbInt
  split_ifs with hleU
  · set u := val bHi
    have hu0 : 0 < u := Fixed.val_pos.mpr hbHi
    have hu1 : u ≤ 1 := by rw [← val_U]; exact Fixed.val_le.mpr hleU
    have hser := tail_unit_series_lower hu0 hu1
    have hser_exp :
        ∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ k * (1 - u ^ k) / ((k * k.factorial : ℕ) : ℝ) =
        -(1 - u) / 1 + (1 - u ^ 2) / 4 - (1 - u ^ 3) / 18 + (1 - u ^ 4) / 96 -
        (1 - u ^ 5) / 600 + (1 - u ^ 6) / 4320 - (1 - u ^ 7) / 35280 +
        (1 - u ^ 8) / 322560 - (1 - u ^ 9) / 3265920 := by
      rw [show Finset.Icc (1 : ℕ) 9 = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide]
      norm_num [Nat.factorial]; ring
    rw [hser_exp] at hser
    have hlog : log u ≤ val (fastLogHi bHi.toNat U.toNat) := by
      have ha_pos : 0 < bHi.toNat := by omega
      have hb_pos : 0 < U.toNat := by decide
      have hfl := (fastLog_sound ha_pos hb_pos).2
      have hcast : ((bHi.toNat : ℝ) / (U.toNat : ℝ)) = u := by
        dsimp only [u]; unfold val
        have h1 : (bHi.toNat : ℤ) = bHi := Int.toNat_of_nonneg hbHi.le
        have h2 : (U.toNat : ℤ) = U := by decide
        rw [← Int.cast_natCast bHi.toNat, h1, ← Int.cast_natCast U.toNat, h2]
      rwa [hcast] at hfl
    let p1l := bHi; let p1h := bHi
    let p2l := dn p1l bHi; let p2h := up p1h bHi
    let p3l := dn p2l bHi; let p3h := up p2h bHi
    let p4l := dn p3l bHi; let p4h := up p3h bHi
    let p5l := dn p4l bHi; let p5h := up p4h bHi
    let p6l := dn p5l bHi; let p6h := up p5h bHi
    let p7l := dn p6l bHi; let p7h := up p6h bHi
    let p8l := dn p7l bHi; let p8h := up p7h bHi
    let p9l := dn p8l bHi
    have hdn_nn : ∀ {x : ℤ}, 0 ≤ x → 0 ≤ dn x bHi := fun hx =>
      Int.ediv_nonneg (mul_nonneg hx hbHi.le) Fixed.unit_z.le
    have hp1l_nn : 0 ≤ p1l := hbHi.le
    have hp2l_nn : 0 ≤ p2l := hdn_nn hp1l_nn
    have hp3l_nn : 0 ≤ p3l := hdn_nn hp2l_nn
    have hp4l_nn : 0 ≤ p4l := hdn_nn hp3l_nn
    have hp5l_nn : 0 ≤ p5l := hdn_nn hp4l_nn
    have hp6l_nn : 0 ≤ p6l := hdn_nn hp5l_nn
    have hp7l_nn : 0 ≤ p7l := hdn_nn hp6l_nn
    have hp8l_nn : 0 ≤ p8l := hdn_nn hp7l_nn
    have h1l : val p1l ≤ u := le_rfl
    have h1h : u ≤ val p1h := le_rfl
    have h2l : val p2l ≤ u ^ 2 := by
      calc val p2l ≤ val p1l * val bHi := val_dn_le p1l bHi
        _ = u ^ 2 := by ring
    have h2h : u ^ 2 ≤ val p2h := by
      calc u ^ 2 = val p1h * val bHi := by ring
        _ ≤ val p2h := le_val_up p1h bHi
    have h3l : val p3l ≤ u ^ 3 := by
      calc val p3l ≤ val p2l * u := val_dn_le p2l bHi
        _ ≤ u ^ 2 * u := mul_le_mul_of_nonneg_right h2l hu0.le
        _ = u ^ 3 := by ring
    have h3h : u ^ 3 ≤ val p3h := by
      calc u ^ 3 = u ^ 2 * u := by ring
        _ ≤ val p2h * u := mul_le_mul_of_nonneg_right h2h hu0.le
        _ ≤ val p3h := le_val_up p2h bHi
    have h4l : val p4l ≤ u ^ 4 := by
      calc val p4l ≤ val p3l * u := val_dn_le p3l bHi
        _ ≤ u ^ 3 * u := mul_le_mul_of_nonneg_right h3l hu0.le
        _ = u ^ 4 := by ring
    have h4h : u ^ 4 ≤ val p4h := by
      calc u ^ 4 = u ^ 3 * u := by ring
        _ ≤ val p3h * u := mul_le_mul_of_nonneg_right h3h hu0.le
        _ ≤ val p4h := le_val_up p3h bHi
    have h5l : val p5l ≤ u ^ 5 := by
      calc val p5l ≤ val p4l * u := val_dn_le p4l bHi
        _ ≤ u ^ 4 * u := mul_le_mul_of_nonneg_right h4l hu0.le
        _ = u ^ 5 := by ring
    have h5h : u ^ 5 ≤ val p5h := by
      calc u ^ 5 = u ^ 4 * u := by ring
        _ ≤ val p4h * u := mul_le_mul_of_nonneg_right h4h hu0.le
        _ ≤ val p5h := le_val_up p4h bHi
    have h6l : val p6l ≤ u ^ 6 := by
      calc val p6l ≤ val p5l * u := val_dn_le p5l bHi
        _ ≤ u ^ 5 * u := mul_le_mul_of_nonneg_right h5l hu0.le
        _ = u ^ 6 := by ring
    have h6h : u ^ 6 ≤ val p6h := by
      calc u ^ 6 = u ^ 5 * u := by ring
        _ ≤ val p5h * u := mul_le_mul_of_nonneg_right h5h hu0.le
        _ ≤ val p6h := le_val_up p5h bHi
    have h7l : val p7l ≤ u ^ 7 := by
      calc val p7l ≤ val p6l * u := val_dn_le p6l bHi
        _ ≤ u ^ 6 * u := mul_le_mul_of_nonneg_right h6l hu0.le
        _ = u ^ 7 := by ring
    have h7h : u ^ 7 ≤ val p7h := by
      calc u ^ 7 = u ^ 6 * u := by ring
        _ ≤ val p6h * u := mul_le_mul_of_nonneg_right h6h hu0.le
        _ ≤ val p7h := le_val_up p6h bHi
    have h8l : val p8l ≤ u ^ 8 := by
      calc val p8l ≤ val p7l * u := val_dn_le p7l bHi
        _ ≤ u ^ 7 * u := mul_le_mul_of_nonneg_right h7l hu0.le
        _ = u ^ 8 := by ring
    have h8h : u ^ 8 ≤ val p8h := by
      calc u ^ 8 = u ^ 7 * u := by ring
        _ ≤ val p7h * u := mul_le_mul_of_nonneg_right h7h hu0.le
        _ ≤ val p8h := le_val_up p7h bHi
    have h9l : val p9l ≤ u ^ 9 := by
      calc val p9l ≤ val p8l * u := val_dn_le p8l bHi
        _ ≤ u ^ 8 * u := mul_le_mul_of_nonneg_right h8l hu0.le
        _ = u ^ 9 := by ring
    have hsub : ∀ x : ℤ, val (U - x) = 1 - val x := fun x => by
      rw [← val_U]; unfold val; push_cast; ring
    have hc1 : (1 - u) / 1 ≤ val (ceilDiv (U - p1l) 1) :=
      (by rw [hsub]; norm_num; linarith : (1 - u) / 1 ≤ val (U - p1l) / (1 : ℤ)).trans (le_val_ceilDiv _ (by norm_num))
    have hf2 : val ((U - p2h) / 4) ≤ (1 - u ^ 2) / 4 :=
      (val_floor_div_le (U - p2h) (by norm_num : (0 : ℤ) < 4)).trans (by rw [hsub]; norm_num; linarith)
    have hc3 : (1 - u ^ 3) / 18 ≤ val (ceilDiv (U - p3l) 18) :=
      (by rw [hsub]; norm_num; linarith : (1 - u ^ 3) / 18 ≤ val (U - p3l) / (18 : ℤ)).trans (le_val_ceilDiv _ (by norm_num))
    have hf4 : val ((U - p4h) / 96) ≤ (1 - u ^ 4) / 96 :=
      (val_floor_div_le (U - p4h) (by norm_num : (0 : ℤ) < 96)).trans (by rw [hsub]; norm_num; linarith)
    have hc5 : (1 - u ^ 5) / 600 ≤ val (ceilDiv (U - p5l) 600) :=
      (by rw [hsub]; norm_num; linarith : (1 - u ^ 5) / 600 ≤ val (U - p5l) / (600 : ℤ)).trans (le_val_ceilDiv _ (by norm_num))
    have hf6 : val ((U - p6h) / 4320) ≤ (1 - u ^ 6) / 4320 :=
      (val_floor_div_le (U - p6h) (by norm_num : (0 : ℤ) < 4320)).trans (by rw [hsub]; norm_num; linarith)
    have hc7 : (1 - u ^ 7) / 35280 ≤ val (ceilDiv (U - p7l) 35280) :=
      (by rw [hsub]; norm_num; linarith : (1 - u ^ 7) / 35280 ≤ val (U - p7l) / (35280 : ℤ)).trans (le_val_ceilDiv _ (by norm_num))
    have hf8 : val ((U - p8h) / 322560) ≤ (1 - u ^ 8) / 322560 :=
      (val_floor_div_le (U - p8h) (by norm_num : (0 : ℤ) < 322560)).trans (by rw [hsub]; norm_num; linarith)
    have hc9 : (1 - u ^ 9) / 3265920 ≤ val (ceilDiv (U - p9l) 3265920) :=
      (by rw [hsub]; norm_num; linarith : (1 - u ^ 9) / 3265920 ≤ val (U - p9l) / (3265920 : ℤ)).trans (le_val_ceilDiv _ (by norm_num))
    have hveq :
        val ((zGridTree.get 0).2 - fastLogHi bHi.toNat U.toNat
          - ceilDiv (U - p1l) 1 + (U - p2h) / 4
          - ceilDiv (U - p3l) 18 + (U - p4h) / 96
          - ceilDiv (U - p5l) 600 + (U - p6h) / 4320
          - ceilDiv (U - p7l) 35280 + (U - p8h) / 322560
          - ceilDiv (U - p9l) 3265920) =
        val (zGridTree.get 0).2 - val (fastLogHi bHi.toNat U.toNat)
          - val (ceilDiv (U - p1l) 1) + val ((U - p2h) / 4)
          - val (ceilDiv (U - p3l) 18) + val ((U - p4h) / 96)
          - val (ceilDiv (U - p5l) 600) + val ((U - p6h) / 4320)
          - val (ceilDiv (U - p7l) 35280) + val ((U - p8h) / 322560)
          - val (ceilDiv (U - p9l) 3265920) := by
      unfold val; push_cast; ring
    have ht1 := tail1_lb
    dsimp only [p1l, p1h, p2l, p2h, p3l, p3h, p4l, p4h, p5l, p5h, p6l, p6h, p7l, p7h, p8l, p8h, p9l] at hveq ⊢
    rw [hveq]
    linarith
  · have hgt : U < bHi := lt_of_not_ge hleU
    have hzk := hz hgt
    have hsound := zGridTree_get_sound zIdx
    rcases hget : zGridTree.get zIdx with ⟨zk, tk⟩
    rw [hget] at hzk hsound
    dsimp only at hzk hsound ⊢
    by_cases hdz : (zk - bHi == 0) = true
    · rw [ite_eq_left hdz]
      have heq : zk = bHi := by
        have := beq_iff_eq.mp hdz; omega
      rw [← heq]; exact hsound.2
    · rw [ite_eq_right hdz]
      have hlt : bHi < zk := by
        have hne : zk - bHi ≠ 0 := fun h => hdz (beq_iff_eq.mpr h)
        omega
      exact midpoint_int_step hbHi hlt hsound.2 le_rfl

end TailGridCert

section GainBounds

/-- Integer lower bound on `TwoEnds.gain (val x)` for `x > 0`. -/
def gainLo (x : ℤ) (zIdx : ℕ) : ℤ :=
  let den := x * (U + x)
  let bLo := (U * U * U) / den
  let bHi := ceilDiv (U * U * U) den
  let phiLo := -fastLogHi (U + x).toNat U.toNat + dn x (U - expNegHi bLo) + tailLbInt bHi zIdx
  let dHi := x - fastLogLo (U + x).toNat U.toNat
  let rLo := (x * x) / (U + x)
  let costHi := ceilDiv (dHi * U) (U + rLo)
  2 * (phiLo - costHi)

/-- Integer lower bound on `deriv TwoEnds.gain` over `[val x0, val x1]`. -/
def gpLo (x0 x1 : ℤ) : ℤ :=
  let b1Lo := (U * U * U) / (x1 * (U + x1))
  let t0Lo := (x0 * U) / (U + x0)
  let t1Hi := ceilDiv (x1 * U) (U + x1)
  let phipLo := t0Lo - up (up t1Hi t1Hi) (expNegHi b1Lo)
  let den0 := U * U + U * x0 + x0 * x0
  let c1Hi := ceilDiv (x1 * U * U) den0
  let d0Lo := max 0 (x0 - fastLogHi (U + x0).toNat U.toNat)
  let rp0Lo := (x0 * (2 * U + x0) * U) / ((U + x0) * (U + x0))
  let r1Hi := ceilDiv (x1 * x1) (U + x1)
  let c2Lo := (dn d0Lo rp0Lo * U * U) / ((U + r1Hi) * (U + r1Hi))
  let costpHi := c1Hi - c2Lo
  2 * (phipLo - costpHi)

lemma fastLog_one_add_sound {x : ℤ} (hx : 0 < x) :
    val (fastLogLo (U + x).toNat U.toNat) ≤ log (1 + val x) ∧
    log (1 + val x) ≤ val (fastLogHi (U + x).toNat U.toNat) := by
  have hUz := u_pos_z
  have ha : 0 < (U + x).toNat := by omega
  have hb : 0 < U.toNat := by decide
  have hfl := fastLog_sound ha hb
  have hcast : (((U + x).toNat : ℝ) / (U.toNat : ℝ)) = 1 + val x := by
    have h1 : ((U + x).toNat : ℤ) = U + x := Int.toNat_of_nonneg (by omega)
    have h2 : (U.toNat : ℤ) = U := by decide
    rw [← Int.cast_natCast (U + x).toNat, h1, ← Int.cast_natCast U.toNat, h2]
    unfold val
    have hu : (U : ℝ) ≠ 0 := Fixed.unit_pos.ne'
    push_cast; field_simp [hu]
  rwa [hcast] at hfl

lemma beta_bounds {x : ℤ} (hx : 0 < x) :
    val ((U * U * U) / (x * (U + x))) ≤ Panels.beta (val x) ∧
    Panels.beta (val x) ≤ val (ceilDiv (U * U * U) (x * (U + x))) := by
  have hUz := u_pos_z
  have hUr := u_pos_r
  have hden : 0 < x * (U + x) := mul_pos hx (by omega)
  have heq : Panels.beta (val x) = ((U * U : ℤ) : ℝ) / ((x * (U + x) : ℤ) : ℝ) := by
    unfold Panels.beta val
    have hx_r : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    have hux : (U : ℝ) + x ≠ 0 := by positivity
    push_cast; field_simp [hUr.ne', hx_r, hux]
  rw [heq]
  constructor
  · exact val_floor_ratio_le (U * U) hden
  · exact le_val_ceil_ratio (U * U) hden

lemma radius_int_bounds {x : ℤ} (hx : 0 < x) :
    val ((x * x) / (U + x)) ≤ Balance.radius (val x) ∧
    Balance.radius (val x) ≤ val (ceilDiv (x * x) (U + x)) := by
  have hUz := u_pos_z
  have hUr := u_pos_r
  have hden : 0 < U + x := by omega
  have heq : Balance.radius (val x) = val (x * x) / ((U + x : ℤ) : ℝ) := by
    unfold Balance.radius val
    have hux : (U : ℝ) + x ≠ 0 := by positivity
    push_cast; field_simp [hUr.ne', hux]
  rw [heq]
  exact ⟨val_floor_div_le (x * x) hden, le_val_ceilDiv (x * x) hden⟩

lemma gainLo_sound {x : ℤ} {zIdx : ℕ} (hx : 0 < x)
    (hz : let bHi := ceilDiv (U * U * U) (x * (U + x)); U < bHi → bHi ≤ (zGridTree.get zIdx).1) :
    val (gainLo x zIdx) ≤ TwoEnds.gain (val x) := by
  have hUz := u_pos_z
  have hx_r : 0 < val x := Fixed.val_pos.mpr hx
  have hden : 0 < x * (U + x) := mul_pos hx (by omega)
  have hb_pos : 0 < Panels.beta (val x) := by unfold Panels.beta; positivity
  set bLo := (U * U * U) / (x * (U + x))
  set bHi := ceilDiv (U * U * U) (x * (U + x))
  have hU3 : (0 : ℤ) < U * U * U := by decide
  have hbLo_nn : 0 ≤ bLo := Int.ediv_nonneg hU3.le hden.le
  have hbHi_pos : 0 < bHi := by
    dsimp only [bHi]; unfold ceilDiv
    have h1 : 1 * (x * (U + x)) ≤ U * U * U + x * (U + x) - 1 := by omega
    have h2 := Int.ediv_le_ediv hden h1
    rw [Int.mul_ediv_cancel _ hden.ne'] at h2; omega
  obtain ⟨hb_lo, hb_hi⟩ := beta_bounds hx
  obtain ⟨hlog_lo, hlog_hi⟩ := fastLog_one_add_sound hx
  have hdens : Panels.density (val x) ≤ val (expNegHi bLo) := by
    unfold Panels.density
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expNeg_sound hbLo_nn).2
  have hmid : val (dn x (U - expNegHi bLo)) ≤ val x * (1 - Panels.density (val x)) := by
    have h1 := val_dn_le x (U - expNegHi bLo)
    have h2 : val (U - expNegHi bLo) = 1 - val (expNegHi bLo) := by
      rw [← val_U]; unfold val; push_cast; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hx_r.le)
  have htail : val (tailLbInt bHi zIdx) ≤ Tilt.tail (Panels.beta (val x)) :=
    tailLbInt_sound hb_pos hbHi_pos hb_hi hz
  have hphi : val (-fastLogHi (U + x).toNat U.toNat + dn x (U - expNegHi bLo) + tailLbInt bHi zIdx) ≤
      Panels.phi (val x) := by
    rw [Tilt.phi_closed hx_r, Tilt.closedForm]
    have hveq : val (-fastLogHi (U + x).toNat U.toNat + dn x (U - expNegHi bLo) + tailLbInt bHi zIdx) =
        -val (fastLogHi (U + x).toNat U.toNat) + val (dn x (U - expNegHi bLo)) + val (tailLbInt bHi zIdx) := by
      unfold val; push_cast; ring
    rw [hveq]; linarith
  -- Upper bound on `Panels.cost (val x)`
  set dHi := x - fastLogLo (U + x).toNat U.toNat
  set rLo := (x * x) / (U + x)
  have hrLo_nn : 0 ≤ rLo := Int.ediv_nonneg (mul_nonneg hx.le hx.le) (by omega)
  have hrLo_le : val rLo ≤ Balance.radius (val x) := (radius_int_bounds hx).1
  have hD_nn : 0 ≤ val x - log (1 + val x) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + val x); linarith
  have hD_le : val x - log (1 + val x) ≤ val dHi := by
    have hveq : val dHi = val x - val (fastLogLo (U + x).toNat U.toNat) := by
      dsimp only [dHi]; unfold val; push_cast; ring
    rw [hveq]; linarith
  have hden_r : 0 < U + rLo := by omega
  have hcost : Panels.cost (val x) ≤ val (ceilDiv (dHi * U) (U + rLo)) := by
    unfold Panels.cost
    have h1 : (val x - log (1 + val x)) / (1 + Balance.radius (val x)) ≤
        val dHi / (1 + val rLo) :=
      div_le_div₀ (hD_nn.trans hD_le) hD_le (by linarith [Fixed.val_nonneg.mpr hrLo_nn]) (by linarith)
    have h2 : val dHi / (1 + val rLo) = (dHi : ℝ) / ((U + rLo : ℤ) : ℝ) := by
      unfold val
      have hu : (U : ℝ) ≠ 0 := Fixed.unit_pos.ne'
      have hur : (U : ℝ) + rLo ≠ 0 := by exact_mod_cast hden_r.ne'
      push_cast; field_simp [hu, hur]
    exact h1.trans (h2.trans_le (le_val_ceil_ratio dHi hden_r))
  unfold TwoEnds.gain gainLo
  have hveq : val (2 * (-fastLogHi (U + x).toNat U.toNat + dn x (U - expNegHi bLo) + tailLbInt bHi zIdx -
      ceilDiv (dHi * U) (U + rLo))) =
      2 * (val (-fastLogHi (U + x).toNat U.toNat + dn x (U - expNegHi bLo) + tailLbInt bHi zIdx) -
        val (ceilDiv (dHi * U) (U + rLo))) := by
    unfold val; push_cast; ring
  dsimp only [bLo, bHi, dHi, rLo] at hveq hphi hcost ⊢
  rw [hveq]; linarith

lemma gain_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt TwoEnds.gain
      (2 * ((t / (1 + t) - (t / (1 + t)) ^ 2 * Panels.density t) -
        (t / (1 + t + t ^ 2) - (t - log (1 + t)) * (t * (2 + t) / (1 + t) ^ 2) / (1 + Balance.radius t) ^ 2))) t := by
  have h1t : 0 < 1 + t := by linarith
  have h1r : 0 < 1 + Balance.radius t := by unfold Balance.radius; positivity
  have hphi := Panels.phi_deriv ht.le
  have hD : HasDerivAt (fun u : ℝ => u - log (1 + u)) (t / (1 + t)) t := by
    have hd := (hasDerivAt_id' t).sub (((hasDerivAt_id' t).const_add 1).log h1t.ne')
    convert hd using 1; field_simp [h1t.ne']; ring
  have hrad : HasDerivAt Balance.radius (t * (2 + t) / (1 + t) ^ 2) t := by
    have hd := ((hasDerivAt_id' t).pow 2).div ((hasDerivAt_id' t).const_add 1) h1t.ne'
    convert hd using 1
    · funext u; simp [Balance.radius]
    · dsimp only [Pi.pow_apply]; field_simp [h1t.ne']; ring
  have hcost : HasDerivAt Panels.cost
      (t / (1 + t + t ^ 2) - (t - log (1 + t)) * (t * (2 + t) / (1 + t) ^ 2) / (1 + Balance.radius t) ^ 2) t := by
    have hd := hD.div (hrad.const_add 1) h1r.ne'
    convert hd using 1
    · funext u; simp [Panels.cost]
    · have h1r_eq : 1 + Balance.radius t = (1 + t + t ^ 2) / (1 + t) := by
        unfold Balance.radius; field_simp [h1t.ne']
      have h1tt : 1 + t + t ^ 2 ≠ 0 := by positivity
      rw [h1r_eq]; field_simp [h1t.ne', h1tt]
  have htot := (hphi.sub hcost).const_mul 2
  convert htot using 1
  · funext u; simp [TwoEnds.gain]
  · unfold Panels.phiSlope; field_simp [h1t.ne']

lemma gpLo_sound {x0 x1 : ℤ} (hx0 : 0 < x0) (h01 : x0 ≤ x1)
    {t : ℝ} (ht0 : val x0 ≤ t) (ht1 : t ≤ val x1) :
    TwoEnds.gain (val x0) + val (gpLo x0 x1) * (t - val x0) ≤ TwoEnds.gain t := by
  have hUz := u_pos_z
  have hUr := u_pos_r
  have hx1 : 0 < x1 := lt_of_lt_of_le hx0 h01
  have hx0_r : 0 < val x0 := Fixed.val_pos.mpr hx0
  have hx1_r : 0 < val x1 := Fixed.val_pos.mpr hx1
  set b1Lo := (U * U * U) / (x1 * (U + x1))
  set t0Lo := (x0 * U) / (U + x0)
  set t1Hi := ceilDiv (x1 * U) (U + x1)
  set phipLo := t0Lo - up (up t1Hi t1Hi) (expNegHi b1Lo)
  set den0 := U * U + U * x0 + x0 * x0
  set c1Hi := ceilDiv (x1 * U * U) den0
  set d0Lo := max 0 (x0 - fastLogHi (U + x0).toNat U.toNat)
  set rp0Lo := (x0 * (2 * U + x0) * U) / ((U + x0) * (U + x0))
  set r1Hi := ceilDiv (x1 * x1) (U + x1)
  set c2Lo := (dn d0Lo rp0Lo * U * U) / ((U + r1Hi) * (U + r1Hi))
  have hU3 : (0 : ℤ) < U * U * U := by decide
  have hb1Lo_nn : 0 ≤ b1Lo := Int.ediv_nonneg hU3.le (mul_pos hx1 (by omega)).le
  have ht1Hi_nn : 0 ≤ t1Hi := by
    dsimp only [t1Hi]; unfold ceilDiv
    exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hux0 : 0 < U + x0 := by omega
  have hux1 : 0 < U + x1 := by omega
  have hden0_pos : 0 < den0 := by dsimp only [den0]; nlinarith
  have hr1Hi_nn : 0 ≤ r1Hi := by
    dsimp only [r1Hi]; unfold ceilDiv
    exact Int.ediv_nonneg (by nlinarith) hux1.le
  have hur1_pos : 0 < U + r1Hi := by omega
  -- Derivative lower bound on `[val x0, val x1]`
  have hderiv_lb : ∀ u ∈ Set.Icc (val x0) (val x1),
      val (gpLo x0 x1) ≤
        2 * ((u / (1 + u) - (u / (1 + u)) ^ 2 * Panels.density u) -
          (u / (1 + u + u ^ 2) - (u - log (1 + u)) * (u * (2 + u) / (1 + u) ^ 2) / (1 + Balance.radius u) ^ 2)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx0_r hu.1
    have hx0_r' : (0 : ℝ) < x0 := by exact_mod_cast hx0
    have hx1_r' : (0 : ℝ) < x1 := by exact_mod_cast hx1
    -- 1. `val t0Lo ≤ u / (1 + u) ≤ val t1Hi`
    have hu_frac_lo : val t0Lo ≤ u / (1 + u) := by
      have h1 : val t0Lo ≤ (x0 : ℝ) / (U + x0 : ℤ) := val_floor_ratio_le x0 hux0
      have h2 : (x0 : ℝ) / (U + x0 : ℤ) = val x0 / (1 + val x0) := by
        unfold val; push_cast; field_simp [hUr.ne', (show (U : ℝ) + x0 ≠ 0 by positivity)]
      have h3 : val x0 / (1 + val x0) ≤ u / (1 + u) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hu.1]
      exact h1.trans (h2.trans_le h3)
    have hu_frac_hi : u / (1 + u) ≤ val t1Hi := by
      have h1 : u / (1 + u) ≤ val x1 / (1 + val x1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hu.2]
      have h2 : val x1 / (1 + val x1) = (x1 : ℝ) / (U + x1 : ℤ) := by
        unfold val; push_cast; field_simp [hUr.ne', (show (U : ℝ) + x1 ≠ 0 by positivity)]
      exact h1.trans (h2.trans_le (le_val_ceil_ratio x1 hux1))
    -- 2. `density u ≤ val (expNegHi b1Lo)`
    have hdens_hi : Panels.density u ≤ val (expNegHi b1Lo) := by
      have hb_le : Panels.beta (val x1) ≤ Panels.beta u := by
        unfold Panels.beta
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hu.2, hu_pos])
      have hb1 := (beta_bounds hx1).1
      unfold Panels.density
      exact (Real.exp_le_exp.mpr (by linarith)).trans (expNeg_sound hb1Lo_nn).2
    have hsq_hi : (u / (1 + u)) ^ 2 * Panels.density u ≤ val (up (up t1Hi t1Hi) (expNegHi b1Lo)) := by
      have h1 : (u / (1 + u)) ^ 2 ≤ val (up t1Hi t1Hi) := by
        calc (u / (1 + u)) ^ 2 = (u / (1 + u)) * (u / (1 + u)) := sq _
          _ ≤ val t1Hi * val t1Hi := mul_le_mul hu_frac_hi hu_frac_hi (by positivity) (Fixed.val_nonneg.mpr ht1Hi_nn)
          _ ≤ val (up t1Hi t1Hi) := le_val_up _ _
      have h2 := mul_le_mul h1 hdens_hi (Real.exp_pos _).le (le_trans (sq_nonneg _) h1)
      exact h2.trans (le_val_up _ _)
    have hphip : val phipLo ≤ u / (1 + u) - (u / (1 + u)) ^ 2 * Panels.density u := by
      have hveq : val phipLo = val t0Lo - val (up (up t1Hi t1Hi) (expNegHi b1Lo)) := by
        dsimp only [phipLo]; unfold val; push_cast; ring
      rw [hveq]; linarith
    -- 3. `u / (1 + u + u ^ 2) ≤ val c1Hi`
    have hc1 : u / (1 + u + u ^ 2) ≤ val c1Hi := by
      have h1 : u / (1 + u + u ^ 2) ≤ val x1 / (1 + val x0 + val x0 ^ 2) :=
        div_le_div₀ hx1_r.le hu.2 (by positivity) (by nlinarith [hu.1, hx0_r])
      have h2 : val x1 / (1 + val x0 + val x0 ^ 2) = ((x1 * U : ℤ) : ℝ) / (den0 : ℝ) := by
        dsimp only [den0]; unfold val; push_cast
        have hd0 : (U : ℝ) ^ 2 + U * x0 + x0 ^ 2 ≠ 0 := by positivity
        field_simp [hUr.ne', hd0]
      exact h1.trans (h2.trans_le (le_val_ceil_ratio (x1 * U) hden0_pos))
    -- 4. `val c2Lo ≤ (u - log (1 + u)) * (u * (2 + u) / (1 + u) ^ 2) / (1 + radius u) ^ 2`
    have hD_lo : val d0Lo ≤ u - log (1 + u) := by
      have hD_mono : val x0 - log (1 + val x0) ≤ u - log (1 + u) := by
        have hDd : ∀ v : ℝ, 0 ≤ v → HasDerivAt (fun w : ℝ => w - log (1 + w)) (v / (1 + v)) v := fun v hv => by
          have hd := (hasDerivAt_id' v).sub (((hasDerivAt_id' v).const_add 1).log (by linarith))
          convert hd using 1; field_simp [(by linarith : 1 + v ≠ 0)]; ring
        have hm : MonotoneOn (fun v : ℝ => v - log (1 + v)) (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun v hv => (hDd v (Set.mem_Ici.mp hv)).continuousAt.continuousWithinAt)
            (fun v hv => (hDd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
            (fun v hv => by
              have hv0 : 0 ≤ v := interior_subset hv
              rw [(hDd v hv0).deriv]; positivity)
        exact hm hx0_r.le hu_pos.le hu.1
      have hD_nn : 0 ≤ u - log (1 + u) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u); linarith
      dsimp only [d0Lo]
      rcases le_total 0 (x0 - fastLogHi (U + x0).toNat U.toNat) with h | h
      · rw [max_eq_right h]
        have hveq : val (x0 - fastLogHi (U + x0).toNat U.toNat) =
            val x0 - val (fastLogHi (U + x0).toNat U.toNat) := by unfold val; push_cast; ring
        rw [hveq]; linarith [(fastLog_one_add_sound hx0).2]
      · rw [max_eq_left h, Fixed.val_zero]; exact hD_nn
    have hrp_lo : val rp0Lo ≤ u * (2 + u) / (1 + u) ^ 2 := by
      have h1 : val rp0Lo ≤ ((x0 * (2 * U + x0) : ℤ) : ℝ) / (((U + x0) * (U + x0) : ℤ) : ℝ) :=
        val_floor_ratio_le (x0 * (2 * U + x0)) (mul_pos hux0 hux0)
      have h2 : ((x0 * (2 * U + x0) : ℤ) : ℝ) / (((U + x0) * (U + x0) : ℤ) : ℝ) =
          val x0 * (2 + val x0) / (1 + val x0) ^ 2 := by
        unfold val; push_cast
        have hux0_r : (U : ℝ) + x0 ≠ 0 := by positivity
        field_simp [hUr.ne', hux0_r]
      have h3 : val x0 * (2 + val x0) / (1 + val x0) ^ 2 ≤ u * (2 + u) / (1 + u) ^ 2 := by
        have heq1 : val x0 * (2 + val x0) / (1 + val x0) ^ 2 = 1 - 1 / (1 + val x0) ^ 2 := by
          field_simp [(by positivity : (1 + val x0) ≠ 0)]; ring
        have heq2 : u * (2 + u) / (1 + u) ^ 2 = 1 - 1 / (1 + u) ^ 2 := by
          field_simp [(by positivity : (1 + u) ≠ 0)]; ring
        rw [heq1, heq2]
        have hsq : (1 + val x0) ^ 2 ≤ (1 + u) ^ 2 := by nlinarith [hu.1, hx0_r]
        linarith [one_div_le_one_div_of_le (by positivity : 0 < (1 + val x0) ^ 2) hsq]
      exact h1.trans (h2.trans_le h3)
    have hrad_hi : Balance.radius u ≤ val r1Hi := by
      have h1 : Balance.radius u ≤ Balance.radius (val x1) := by
        unfold Balance.radius
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 0 ≤ (val x1 - u) * (val x1 + u + val x1 * u) :=
          mul_nonneg (by linarith [hu.2]) (by positivity)
        nlinarith
      exact h1.trans (radius_int_bounds hx1).2
    have hd0_nn : 0 ≤ d0Lo := le_max_left _ _
    have hrp0_nn : 0 ≤ rp0Lo :=
      Int.ediv_nonneg (mul_nonneg (mul_nonneg hx0.le (by omega)) hUz.le) (mul_pos hux0 hux0).le
    have hdn_nn : 0 ≤ dn d0Lo rp0Lo := Int.ediv_nonneg (mul_nonneg hd0_nn hrp0_nn) Fixed.unit_z.le
    have hc2 : val c2Lo ≤ (u - log (1 + u)) * (u * (2 + u) / (1 + u) ^ 2) / (1 + Balance.radius u) ^ 2 := by
      have hnum : val (dn d0Lo rp0Lo) ≤ (u - log (1 + u)) * (u * (2 + u) / (1 + u) ^ 2) :=
        (val_dn_le d0Lo rp0Lo).trans (mul_le_mul hD_lo hrp_lo (Fixed.val_nonneg.mpr hrp0_nn)
          ((Fixed.val_nonneg.mpr hd0_nn).trans hD_lo))
      have h1 : val c2Lo ≤ val (dn d0Lo rp0Lo) / (1 + val r1Hi) ^ 2 := by
        have ha := val_floor_div_le (dn d0Lo rp0Lo * U * U) (mul_pos hur1_pos hur1_pos)
        refine ha.trans_eq ?_
        unfold val; push_cast
        have hur1_r : (U : ℝ) + r1Hi ≠ 0 := by exact_mod_cast hur1_pos.ne'
        field_simp [hUr.ne', hur1_r]
      have hrad_nn : 0 ≤ Balance.radius u := by unfold Balance.radius; positivity
      have hden_le : (1 + Balance.radius u) ^ 2 ≤ (1 + val r1Hi) ^ 2 := by nlinarith
      exact h1.trans (div_le_div₀ ((Fixed.val_nonneg.mpr hdn_nn).trans hnum) hnum (by positivity) hden_le)
    have hveq : val (gpLo x0 x1) = 2 * (val phipLo - (val c1Hi - val c2Lo)) := by
      unfold gpLo; dsimp only [b1Lo, t0Lo, t1Hi, phipLo, den0, c1Hi, d0Lo, rp0Lo, r1Hi, c2Lo]
      unfold val; push_cast; ring
    rw [hveq]; linarith
  -- Integrate via MVT (`monotoneOn_of_deriv_nonneg`)
  let f : ℝ → ℝ := fun u => TwoEnds.gain u - TwoEnds.gain (val x0) - val (gpLo x0 x1) * (u - val x0)
  have hfd : ∀ u ∈ Set.Icc (val x0) (val x1),
      HasDerivAt f
        (2 * ((u / (1 + u) - (u / (1 + u)) ^ 2 * Panels.density u) -
          (u / (1 + u + u ^ 2) - (u - log (1 + u)) * (u * (2 + u) / (1 + u) ^ 2) / (1 + Balance.radius u) ^ 2)) -
          val (gpLo x0 x1)) u := fun u hu => by
    have hd := ((gain_deriv (lt_of_lt_of_le hx0_r hu.1)).sub_const (TwoEnds.gain (val x0))).sub
      (((hasDerivAt_id' u).sub_const (val x0)).const_mul (val (gpLo x0 x1)))
    convert hd using 1; ring
  have hf_mono : MonotoneOn f (Set.Icc (val x0) (val x1)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hfd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hfd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hfd u (interior_subset hu)).deriv]; linarith [hderiv_lb u (interior_subset hu)])
  have h0 : f (val x0) = 0 := by simp [f]
  have hge := hf_mono ⟨le_rfl, Fixed.val_le.mpr h01⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [f] at hge h0
  linarith

lemma log_radius_linear_upper {x0 x1 : ℤ} (hx0 : 0 < x0) (h01 : x0 ≤ x1)
    {t : ℝ} (ht0 : val x0 ≤ t) (ht1 : t ≤ val x1) :
    log (Balance.radius t) ≤
      val (fastLogHi (ceilDiv (x0 * x0) (U + x0)).toNat U.toNat) +
      val (ceilDiv ((2 * U + x0) * U * U) (x0 * (U + x0))) * (t - val x0) := by
  have hUz := u_pos_z
  have hUr := u_pos_r
  have hx0_r : 0 < val x0 := Fixed.val_pos.mpr hx0
  have hux0 : 0 < U + x0 := by omega
  have hden : 0 < x0 * (U + x0) := mul_pos hx0 hux0
  set r0Hi := ceilDiv (x0 * x0) (U + x0)
  have hr0Hi_pos : 0 < r0Hi := by
    dsimp only [r0Hi]; unfold ceilDiv
    have h1 : 1 * (U + x0) ≤ x0 * x0 + (U + x0) - 1 := by nlinarith
    have := Int.ediv_le_ediv hux0 h1
    rw [Int.mul_ediv_cancel _ hux0.ne'] at this; omega
  set slopeHi := ceilDiv ((2 * U + x0) * U * U) (x0 * (U + x0))
  -- At `t = val x0`: `log (radius (val x0)) ≤ val (fastLogHi r0Hi.toNat U.toNat)`
  have hbase : log (Balance.radius (val x0)) ≤ val (fastLogHi r0Hi.toNat U.toNat) := by
    have hrad0 : 0 < Balance.radius (val x0) := by unfold Balance.radius; positivity
    have hle := (radius_int_bounds hx0).2
    have hlog1 : log (Balance.radius (val x0)) ≤ log (val r0Hi) := Real.log_le_log hrad0 hle
    have hfl := (fastLog_sound (by omega : 0 < r0Hi.toNat) (by decide : 0 < U.toNat)).2
    have hcast : ((r0Hi.toNat : ℝ) / (U.toNat : ℝ)) = val r0Hi := by
      have h1 : (r0Hi.toNat : ℤ) = r0Hi := Int.toNat_of_nonneg hr0Hi_pos.le
      have h2 : (U.toNat : ℤ) = U := by decide
      rw [← Int.cast_natCast r0Hi.toNat, h1, ← Int.cast_natCast U.toNat, h2]; rfl
    rw [hcast] at hfl
    exact hlog1.trans hfl
  -- Derivative of `log (radius u)` is `(2 + u) / (u * (1 + u))`, decreasing in `u`!
  have hdlr : ∀ u : ℝ, 0 < u → HasDerivAt (fun v => log (Balance.radius v)) ((2 + u) / (u * (1 + u))) u := by
    intro u hu
    have hrad : HasDerivAt Balance.radius (u * (2 + u) / (1 + u) ^ 2) u := by
      have hd := ((hasDerivAt_id' u).pow 2).div ((hasDerivAt_id' u).const_add 1) (by positivity)
      convert hd using 1
      · funext v; simp [Balance.radius]
      · dsimp only [Pi.pow_apply]; field_simp [(by positivity : 1 + u ≠ 0)]; ring
    have hrad_pos : 0 < Balance.radius u := by unfold Balance.radius; positivity
    convert hrad.log hrad_pos.ne' using 1
    unfold Balance.radius; field_simp [hu.ne', (by positivity : 1 + u ≠ 0)]
  have hslope_ub : ∀ u ∈ Set.Icc (val x0) (val x1), (2 + u) / (u * (1 + u)) ≤ val slopeHi := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx0_r hu.1
    have h1 : (2 + u) / (u * (1 + u)) ≤ (2 + val x0) / (val x0 * (1 + val x0)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac : 0 ≤ (u - val x0) * (2 + 2 * val x0 + 2 * u + val x0 * u) :=
        mul_nonneg (by linarith [hu.1]) (by positivity)
      nlinarith
    have h2 : (2 + val x0) / (val x0 * (1 + val x0)) = (((2 * U + x0) * U : ℤ) : ℝ) / ((x0 * (U + x0) : ℤ) : ℝ) := by
      unfold val; push_cast
      have h1' : (x0 : ℝ) ≠ 0 := by exact_mod_cast hx0.ne'
      have h2' : (U : ℝ) + x0 ≠ 0 := by exact_mod_cast hux0.ne'
      field_simp [hUr.ne', h1', h2']
    exact h1.trans (h2.trans_le (le_val_ceil_ratio ((2 * U + x0) * U) hden))
  let f : ℝ → ℝ := fun u => val slopeHi * (u - val x0) - (log (Balance.radius u) - log (Balance.radius (val x0)))
  have hfd : ∀ u ∈ Set.Icc (val x0) (val x1),
      HasDerivAt f (val slopeHi - (2 + u) / (u * (1 + u))) u := fun u hu => by
    have hd := (((hasDerivAt_id' u).sub_const (val x0)).const_mul (val slopeHi)).sub
      ((hdlr u (lt_of_lt_of_le hx0_r hu.1)).sub_const (log (Balance.radius (val x0))))
    convert hd using 1; ring
  have hf_mono : MonotoneOn f (Set.Icc (val x0) (val x1)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hfd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hfd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hfd u (interior_subset hu)).deriv]; linarith [hslope_ub u (interior_subset hu)])
  have h0 : f (val x0) = 0 := by simp [f]
  have hge := hf_mono ⟨le_rfl, Fixed.val_le.mpr h01⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [f] at hge h0
  linarith

/-- Small-`x` tail (`0 < x ≤ 1/8`): exact algebra from `Panels.phi_small` and `Panels.log_gap`. -/
lemma gain_small_x {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 8) :
    0 ≤ TwoEnds.gain x ∧ log (1 + Balance.radius x ^ 2) ≤ 2 * TwoEnds.gain x ∧ Balance.radius x ≤ 1 / 72 := by
  set r := Balance.radius x
  have hr_pos : 0 < r := by dsimp only [r]; unfold Balance.radius; positivity
  have hr_le : r ≤ 1 / 72 := by
    dsimp only [r]; unfold Balance.radius
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hphi := Panels.phi_small hx0.le
  have hgap := Panels.log_gap hx0.le
  have hdiff : Panels.floorSmall x - Panels.cost x = r * (x - log (1 + x)) / (1 + r) - x ^ 5 / 4 := by
    unfold Panels.floorSmall Panels.cost
    change x - log (1 + x) - x ^ 5 / 4 - (x - log (1 + x)) / (1 + r) = _
    field_simp [(by positivity : 1 + r ≠ 0)]; ring
  have hx5 : x ^ 5 ≤ 81 / 512 * r ^ 2 := by
    have he : x ^ 5 = x * (1 + x) ^ 2 * r ^ 2 := by
      dsimp only [r]; unfold Balance.radius; field_simp [(by positivity : 1 + x ≠ 0)]
    rw [he]
    have hcoeff : x * (1 + x) ^ 2 ≤ 81 / 512 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg r)
  have hterm1 : 36 / 73 * r ^ 2 ≤ r * (x - log (1 + x)) / (1 + r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hgap hr_pos.le, sq_nonneg r]
  have hgain_lb : 4 * (36 / 73 - 81 / 2048) * r ^ 2 ≤ 2 * TwoEnds.gain x := by
    unfold TwoEnds.gain; linarith [hphi, hdiff, hx5, hterm1]
  have hlog_le : log (1 + r ^ 2) ≤ r ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + r ^ 2); linarith
  have hquad : r ^ 2 ≤ 4 * (36 / 73 - 81 / 2048) * r ^ 2 := by nlinarith [sq_nonneg r]
  refine ⟨by nlinarith [sq_nonneg r], hlog_le.trans (hquad.trans hgain_lb), hr_le⟩

/-- Large-`x` tail (`x ≥ 40`): exact bound from `Panels.phi_large`. -/
lemma gain_large_x {x : ℝ} (hx : 40 ≤ x) :
    2 * (log x - 1578 / 1000) ≤ TwoEnds.gain x := by
  have hx0 : 0 < x := by linarith
  have hphi := Panels.phi_large hx0.le
  unfold Panels.floorLarge at hphi
  set w := 1 / (1 + x)
  have hw0 : 0 < w := by dsimp only [w]; positivity
  have hw1 : w ≤ 1 := by dsimp only [w]; rw [div_le_one (by linarith)]; linarith
  have hcorr : 0 ≤ Panels.correction w := by
    unfold Panels.correction
    have hw5 : w ^ 5 ≤ w ^ 2 := pow_le_pow_of_le_one hw0.le hw1 (by decide : 2 ≤ 5)
    nlinarith [pow_nonneg hw0.le 3]
  have hcost : Panels.cost x ≤ 1 := by
    unfold Panels.cost Balance.radius
    have hlog_nn : 0 ≤ log (1 + x) := Real.log_nonneg (by linarith)
    rw [div_le_one (by positivity)]
    have heq : 1 + x ^ 2 / (1 + x) = (1 + x + x ^ 2) / (1 + x) := by field_simp [(by linarith : 1 + x ≠ 0)]
    rw [heq, le_div_iff₀ (by linarith)]
    nlinarith
  have hlog : log x ≤ log (1 + x) := Real.log_le_log hx0 (by linarith)
  unfold TwoEnds.gain
  linarith

end GainBounds

section ConvexSupportCert

/-- Verifies discrete convexity of `V` at indices `1..n`: `V[j] - V[j-1] ≤ V[j+1] - V[j]`. -/
def checkVConvex (V : VTree) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      let j := k + 1
      decide (V.get j - V.get (j - 1) ≤ V.get (j + 1) - V.get j) &&
      checkVConvex V k

lemma checkVConvex_sound {V : VTree} : ∀ {n : ℕ}, checkVConvex V n = true →
    ∀ j, 1 ≤ j → j ≤ n → V.get j - V.get (j - 1) ≤ V.get (j + 1) - V.get j
  | 0, _, j, hj1, hj0 => by omega
  | k + 1, h, j, hj1, hjk => by
    simp only [checkVConvex, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases (Nat.lt_or_eq_of_le hjk) with hlt | rfl
    · exact checkVConvex_sound h.2 j hj1 (Nat.lt_succ_iff.mp hlt)
    · exact h.1

/-- `O(1)` support-witness check certifying `L(p) = (lamNum/100)*p*val(lr) - val(g) ≤ vInterp V p`
on all of `[1/16, 1]`. -/
def checkSupport (V : VTree) (lamNum : ℤ) (lr g : ℤ) (w : ℕ) : Bool :=
  decide (w ≤ 240 ∧
    (w = 0 ∨ (V.get w - V.get (w - 1)) * 25600 ≤ lamNum * lr) ∧
    (w = 240 ∨ lamNum * lr ≤ (V.get (w + 1) - V.get w) * 25600) ∧
    lamNum * (256 + 16 * (w : ℤ)) * lr - 409600 * g ≤ 409600 * V.get w)

lemma support_le_grid {V : VTree} (hconv : ∀ j, 1 ≤ j → j ≤ 239 → V.get j - V.get (j - 1) ≤ V.get (j + 1) - V.get j)
    {lamNum lr g : ℤ} {w : ℕ} (hsup : checkSupport V lamNum lr g w = true) :
    ∀ k ≤ 240, ((lamNum : ℝ) / 100) * pGrid k * val lr - val g ≤ val (V.get k) := by
  simp only [checkSupport, decide_eq_true_eq] at hsup
  obtain ⟨hw240, hleft, hright, hval⟩ := hsup
  -- Work in scaled integer units: `S(k) = lamNum * (256 + 16*k) * lr - 409600 * g ≤ 409600 * V.get k`!
  suffices hint : ∀ k : ℕ, k ≤ 240 → lamNum * (256 + 16 * (k : ℤ)) * lr - 409600 * g ≤ 409600 * V.get k by
    intro k hk
    have h1 := hint k hk
    have h1r : ((lamNum * (256 + 16 * (k : ℤ)) * lr - 409600 * g : ℤ) : ℝ) ≤ ((409600 * V.get k : ℤ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1r
    unfold pGrid val
    have hu : (0 : ℝ) < U := Fixed.unit_pos
    have hscale : (0 : ℝ) < 409600 * U := by positivity
    rw [sub_le_iff_le_add]
    have hmul : ((lamNum : ℝ) / 100 * (↑(256 + 16 * k) / 4096) * (↑lr / ↑U)) * (409600 * ↑U) ≤
        (↑(V.get k) / ↑U + ↑g / ↑U) * (409600 * ↑U) := by
      have hcast : ((256 + 16 * k : ℕ) : ℝ) = 256 + 16 * (k : ℝ) := by push_cast; ring
      rw [hcast]
      field_simp [hu.ne']
      linarith
    exact le_of_mul_le_mul_right hmul hscale
  -- Discrete slope monotonicity: `j1 ≤ j2 ≤ 239 → V[j1+1] - V[j1] ≤ V[j2+1] - V[j2]`
  have hslope_mono : ∀ j1 j2, j1 ≤ j2 → j2 ≤ 239 → V.get (j1 + 1) - V.get j1 ≤ V.get (j2 + 1) - V.get j2 := by
    intro j1 j2 h12 h2
    induction j2 with
    | zero =>
      have : j1 = 0 := by omega
      subst this; exact le_rfl
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le h12 with hlt | rfl
      · have hle_m : j1 ≤ m := Nat.lt_succ_iff.mp hlt
        exact (ih hle_m (by omega)).trans (hconv (m + 1) (by omega) h2)
      · exact le_rfl
  intro k hk
  rcases le_total w k with hwk | hkw
  · -- Induct upwards from `w` to `k`
    have hstep : ∀ d, w + d ≤ 240 → lamNum * (256 + 16 * ((w + d : ℕ) : ℤ)) * lr - 409600 * g ≤ 409600 * V.get (w + d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hval
      | succ d ih =>
        intro hd
        have hw_ne : w ≠ 240 := by omega
        have hr0 : lamNum * lr ≤ (V.get (w + 1) - V.get w) * 25600 := hright.resolve_left hw_ne
        have hr_d : lamNum * lr ≤ (V.get (w + d + 1) - V.get (w + d)) * 25600 :=
          hr0.trans (mul_le_mul_of_nonneg_right (hslope_mono w (w + d) (by omega) (by omega)) (by norm_num))
        have hprev := ih (by omega)
        have hcast : ((w + (d + 1) : ℕ) : ℤ) = ((w + d : ℕ) : ℤ) + 1 := by omega
        rw [hcast, show w + (d + 1) = w + d + 1 by omega]
        linarith
    have := hstep (k - w) (by omega)
    rwa [show w + (k - w) = k by omega] at this
  · -- Induct downwards from `w` to `k`
    have hstep : ∀ d, d ≤ w → lamNum * (256 + 16 * ((w - d : ℕ) : ℤ)) * lr - 409600 * g ≤ 409600 * V.get (w - d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hval
      | succ d ih =>
        intro hd
        have hw_ne : w ≠ 0 := by omega
        have hl0 : (V.get w - V.get (w - 1)) * 25600 ≤ lamNum * lr := hleft.resolve_left hw_ne
        have hmono_d := hslope_mono (w - d - 1) (w - 1) (by omega) (by omega)
        rw [show w - d - 1 + 1 = w - d by omega, show w - 1 + 1 = w by omega] at hmono_d
        have hl_d : (V.get (w - d) - V.get (w - d - 1)) * 25600 ≤ lamNum * lr :=
          (mul_le_mul_of_nonneg_right hmono_d (by norm_num)).trans hl0
        have hprev := ih (by omega)
        have hcast : ((w - (d + 1) : ℕ) : ℤ) + 1 = ((w - d : ℕ) : ℤ) := by omega
        have hsub : w - (d + 1) = w - d - 1 := by omega
        rw [hsub] at hcast ⊢
        rw [← hcast] at hprev
        linarith
    have := hstep (w - k) (by omega)
    rwa [show w - (w - k) = k by omega] at this

lemma support_le_vInterp {V : VTree}
    (hconv : ∀ j, 1 ≤ j → j ≤ 239 → V.get j - V.get (j - 1) ≤ V.get (j + 1) - V.get j)
    {lamNum lr g : ℤ} {w : ℕ} (hsup : checkSupport V lamNum lr g w = true)
    {b : ℕ} (hb : b < 240) {p : ℝ} (hp0 : pGrid b ≤ p) (hp1 : p ≤ pGrid (b + 1)) :
    ((lamNum : ℝ) / 100) * p * val lr - val g ≤ vInterp V b p := by
  have hb0 := support_le_grid hconv hsup b (by omega)
  have hb1 := support_le_grid hconv hsup (b + 1) (by omega)
  set t := (p - pGrid b) * 256
  have hp_gap : pGrid (b + 1) - pGrid b = 1 / 256 := by unfold pGrid; push_cast; ring
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  have hp_eq : p = (1 - t) * pGrid b + t * pGrid (b + 1) := by
    dsimp only [t]; rw [show pGrid (b + 1) = pGrid b + 1 / 256 by linarith [hp_gap]]; ring
  unfold vInterp
  dsimp only [t] at ht0 ht1 hp_eq ⊢
  have hlin : ((lamNum : ℝ) / 100) * p * val lr - val g =
      (1 - t) * (((lamNum : ℝ) / 100) * pGrid b * val lr - val g) +
      t * (((lamNum : ℝ) / 100) * pGrid (b + 1) * val lr - val g) := by
    conv_lhs => rw [hp_eq]
    ring
  rw [hlin]
  nlinarith

/-- Single `x`-cell check (verifies `gp > 0`, `zIdx` guard, `cold`, and all 4 support witnesses). -/
def checkXCell (c : XCell) : Bool :=
  let bHi := ceilDiv (U * U * U) (c.x0 * (U + c.x0))
  let g0 := gainLo c.x0 c.zIdx
  let gp := gpLo c.x0 c.x1
  let r0Lo := (c.x0 * c.x0) / (U + c.x0)
  let r0Hi := ceilDiv (c.x0 * c.x0) (U + c.x0)
  let r1Hi := ceilDiv (c.x1 * c.x1) (U + c.x1)
  let lr0 := fastLogHi r0Hi.toNat U.toNat
  let slopeHi := ceilDiv ((2 * U + c.x0) * U * U) (c.x0 * (U + c.x0))
  let dx := c.x1 - c.x0
  let lr1 := lr0 + up slopeHi dx
  let g1 := g0 + dn gp dx
  decide (0 < c.x0 ∧ c.x0 < c.x1 ∧ 0 < gp ∧
    (bHi ≤ U ∨ bHi ≤ (zGridTree.get c.zIdx).1) ∧
    (3 * r0Lo > U ∨ 2 * g0 ≥ fastLogHi (U * U + r1Hi * r1Hi).toNat (U * U).toNat)) &&
  checkSupport v1Tree 100 lr0 g0 c.w1_0 &&
  checkSupport v1Tree 100 lr1 g1 c.w1_1 &&
  checkSupport v88Tree 88 lr0 g0 c.w88_0 &&
  checkSupport v88Tree 88 lr1 g1 c.w88_1

/-- Contiguity and cell check over the full `x`-partition `[U/8, 40*U]`. -/
def checkXCellsFrom (cur : ℤ) : List XCell → Bool
  | [] => decide (cur == 40 * U)
  | c :: rest => decide (c.x0 == cur) && checkXCell c && checkXCellsFrom c.x1 rest

/-- Tail witnesses for `x ≤ 1/8` and `x ≥ 40`. -/
def checkTails : Bool :=
  let g40 := 2 * (fastLogLo 40 1 - 1578000000000)
  let lr40 := fastLogHi 40 1
  checkSupport v1Tree 100 (fastLogHi 1 72) 0 w1Lo &&
  checkSupport v88Tree 88 (fastLogHi 1 72) 0 w88Lo &&
  checkSupport v1Tree 100 lr40 g40 w1Hi &&
  checkSupport v88Tree 88 lr40 g40 w88Hi

theorem vConvex_cert :
    checkVConvex v1Tree 239 = true ∧
    checkVConvex v88Tree 239 = true ∧
    checkTails = true := by
  decide +kernel

theorem xCells_cert : checkXCellsFrom (U / 8) xCellList = true := by
  decide +kernel

lemma v1_convex : ∀ j, 1 ≤ j → j ≤ 239 → v1Tree.get j - v1Tree.get (j - 1) ≤ v1Tree.get (j + 1) - v1Tree.get j :=
  checkVConvex_sound vConvex_cert.1

lemma v88_convex : ∀ j, 1 ≤ j → j ≤ 239 → v88Tree.get j - v88Tree.get (j - 1) ≤ v88Tree.get (j + 1) - v88Tree.get j :=
  checkVConvex_sound vConvex_cert.2.1

lemma xCells_cover_nonempty {x : ℝ} (hlo : 1 / 8 ≤ x) (hhi : x ≤ 40) :
    ∃ c ∈ xCellList, checkXCell c = true ∧ val c.x0 ≤ x ∧ x ≤ val c.x1 := by
  have h18 : val (U / 8) = 1 / 8 := by unfold val; norm_num [U, Fixed.unit]
  have aux : ∀ {cur : ℤ} {c : XCell} {rest : List XCell},
      checkXCellsFrom cur (c :: rest) = true → val cur ≤ x → x ≤ 40 →
      ∃ e ∈ (c :: rest), checkXCell e = true ∧ val e.x0 ≤ x ∧ x ≤ val e.x1 := by
    intro cur c rest
    induction rest generalizing cur c with
    | nil =>
      intro h hlo' hhi'
      simp only [checkXCellsFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have h40 : val c.x1 = 40 := by rw [h.2]; unfold val; norm_num [U, Fixed.unit]
      exact ⟨c, by simp, h.1.2, h.1.1 ▸ hlo', h40.symm ▸ hhi'⟩
    | cons d rest ih =>
      intro h hlo' hhi'
      rw [checkXCellsFrom] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases le_total x (val c.x1) with hxle | hxge
      · exact ⟨c, by simp, h.1.2, h.1.1 ▸ hlo', hxle⟩
      · obtain ⟨e, he_mem, he_chk, he0, he1⟩ := ih h.2 hxge hhi'
        exact ⟨e, List.mem_cons_of_mem c he_mem, he_chk, he0, he1⟩
  have hne : xCellList ≠ [] := by decide
  cases hlist : xCellList with
  | nil => exact absurd hlist hne
  | cons c rest =>
    have hcert := xCells_cert
    rw [hlist] at hcert
    exact aux hcert (h18.symm ▸ hlo) hhi

lemma cold_gain {x : ℝ} (hx : 0 < x) (hr : Balance.radius x ≤ 1 / 3) :
    log (1 + Balance.radius x ^ 2) ≤ 2 * TwoEnds.gain x := by
  rcases le_total x (1 / 8) with hx18 | hx18
  · exact (gain_small_x hx hx18).2.1
  · have hx40 : x ≤ 40 := by
      by_contra! hgt
      have hrad : 1 / 3 < Balance.radius x := by
        unfold Balance.radius; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith
    obtain ⟨c, _, hchk, hx0_le, hx1_le⟩ := xCells_cover_nonempty hx18 hx40
    simp only [checkXCell, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hx0_pos, hx01, hgp_pos, hzg, hcold⟩, _⟩, _⟩, _⟩, _⟩ := hchk
    have hUz := u_pos_z
    have hr0_le : 3 * ((c.x0 * c.x0) / (U + c.x0)) ≤ U := by
      have hrad_c0 : Balance.radius (val c.x0) ≤ Balance.radius x := by
        unfold Balance.radius
        have hx0r := Fixed.val_pos.mpr hx0_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 0 ≤ (x - val c.x0) * (x + val c.x0 + x * val c.x0) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith
      have hle : val ((c.x0 * c.x0) / (U + c.x0)) ≤ 1 / 3 :=
        (radius_int_bounds hx0_pos).1.trans (hrad_c0.trans hr)
      unfold val at hle
      rw [div_le_div_iff₀ Fixed.unit_pos (by norm_num : (0 : ℝ) < 3)] at hle
      exact_mod_cast (by linarith : 3 * (((c.x0 * c.x0) / (U + c.x0) : ℤ) : ℝ) ≤ U)
    have hcold' : 2 * gainLo c.x0 c.zIdx ≥
        fastLogHi (U * U + ceilDiv (c.x1 * c.x1) (U + c.x1) * ceilDiv (c.x1 * c.x1) (U + c.x1)).toNat (U * U).toNat :=
      hcold.resolve_left (by omega)
    have hgain_x0 : val (gainLo c.x0 c.zIdx) ≤ TwoEnds.gain (val c.x0) :=
      gainLo_sound hx0_pos (fun hgt => hzg.resolve_left (by omega))
    have hgain_x : TwoEnds.gain (val c.x0) ≤ TwoEnds.gain x := by
      have hgp := gpLo_sound hx0_pos hx01.le hx0_le hx1_le
      have hgp_nn : 0 ≤ val (gpLo c.x0 c.x1) := Fixed.val_nonneg.mpr hgp_pos.le
      nlinarith
    set r1Hi := ceilDiv (c.x1 * c.x1) (U + c.x1)
    have hx1_pos : 0 < c.x1 := lt_trans hx0_pos hx01
    have hr1_nn : 0 ≤ r1Hi := by
      dsimp only [r1Hi]; unfold ceilDiv
      exact Int.ediv_nonneg (by nlinarith) (by omega)
    have hrad_le : Balance.radius x ≤ val r1Hi := by
      have h1 : Balance.radius x ≤ Balance.radius (val c.x1) := by
        unfold Balance.radius
        have hx1r := Fixed.val_pos.mpr hx1_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 0 ≤ (val c.x1 - x) * (val c.x1 + x + val c.x1 * x) :=
          mul_nonneg (by linarith) (by positivity)
        nlinarith
      exact h1.trans (radius_int_bounds hx1_pos).2
    have hrad_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
    have hlog1 : log (1 + Balance.radius x ^ 2) ≤ log (1 + val r1Hi ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hU2_pos : 0 < U * U + r1Hi * r1Hi := by nlinarith
    have hfl := (fastLog_sound (by omega : 0 < (U * U + r1Hi * r1Hi).toNat)
      (by decide : 0 < (U * U).toNat)).2
    have hcast : (((U * U + r1Hi * r1Hi).toNat : ℝ) / ((U * U).toNat : ℝ)) = 1 + val r1Hi ^ 2 := by
      have h1 : ((U * U + r1Hi * r1Hi).toNat : ℤ) = U * U + r1Hi * r1Hi :=
        Int.toNat_of_nonneg (by nlinarith)
      have h2 : ((U * U).toNat : ℤ) = U * U := by decide
      rw [← Int.cast_natCast (U * U + r1Hi * r1Hi).toNat, h1, ← Int.cast_natCast (U * U).toNat, h2]
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    rw [hcast] at hfl
    have h2g : val (fastLogHi (U * U + r1Hi * r1Hi).toNat (U * U).toNat) ≤ 2 * val (gainLo c.x0 c.zIdx) := by
      have h := Fixed.val_le.mpr hcold'
      refine h.trans_eq ?_
      unfold val; push_cast; ring
    linarith

lemma envelope_bound {x : ℝ} (hx : 0 < x) {b : ℕ} (hb : b < 240)
    {p : ℝ} (hp0 : pGrid b ≤ p) (hp1 : p ≤ pGrid (b + 1)) :
    p * log (Balance.radius x) - TwoEnds.gain x ≤ vInterp v1Tree b p ∧
    (22 / 25) * p * log (Balance.radius x) - TwoEnds.gain x ≤ vInterp v88Tree b p := by
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < pGrid b := by unfold pGrid; positivity
    linarith
  have hp_le1 : p ≤ 1 := by
    have : pGrid (b + 1) ≤ 1 := by
      unfold pGrid; rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : 256 + 16 * (b + 1) ≤ 4096)
    linarith
  have htails := vConvex_cert.2.2
  simp only [checkTails, Bool.and_eq_true] at htails
  obtain ⟨⟨⟨ht1_lo, ht88_lo⟩, ht1_hi⟩, ht88_hi⟩ := htails
  rcases le_total x (1 / 8) with hx18 | hx18
  · obtain ⟨hg_nn, _, hr_le⟩ := gain_small_x hx hx18
    have hlr : log (Balance.radius x) ≤ val (fastLogHi 1 72) :=
      (Real.log_le_log (by unfold Balance.radius; positivity) hr_le).trans
        (by simpa using (fastLog_sound (by decide : 0 < 1) (by decide : 0 < 72)).2)
    have hv1 := support_le_vInterp v1_convex ht1_lo hb hp0 hp1
    have hv88 := support_le_vInterp v88_convex ht88_lo hb hp0 hp1
    norm_num [Fixed.val_zero] at hv1 hv88
    exact ⟨by nlinarith, by nlinarith⟩
  · rcases le_total x 40 with hx40 | hx40
    · obtain ⟨c, _, hchk, hx0_le, hx1_le⟩ := xCells_cover_nonempty hx18 hx40
      simp only [checkXCell, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨⟨hx0_pos, hx01, hgp_pos, hzg, _⟩, hs1_0⟩, hs1_1⟩, hs88_0⟩, hs88_1⟩ := hchk
      set g0 := gainLo c.x0 c.zIdx
      set gp := gpLo c.x0 c.x1
      set r0Hi := ceilDiv (c.x0 * c.x0) (U + c.x0)
      set lr0 := fastLogHi r0Hi.toNat U.toNat
      set slopeHi := ceilDiv ((2 * U + c.x0) * U * U) (c.x0 * (U + c.x0))
      set dx := c.x1 - c.x0
      set lr1 := lr0 + up slopeHi dx
      set g1 := g0 + dn gp dx
      have hgain_x0 : val g0 ≤ TwoEnds.gain (val c.x0) :=
        gainLo_sound hx0_pos (fun hgt => hzg.resolve_left (by omega))
      have hgain_lin : val g0 + val gp * (x - val c.x0) ≤ TwoEnds.gain x := by
        linarith [gpLo_sound hx0_pos hx01.le hx0_le hx1_le]
      have hlr_lin : log (Balance.radius x) ≤ val lr0 + val slopeHi * (x - val c.x0) :=
        log_radius_linear_upper hx0_pos hx01.le hx0_le hx1_le
      have hdx_pos : 0 < val c.x1 - val c.x0 := by
        have := Fixed.val_lt.mpr hx01; linarith
      set θ := (x - val c.x0) / (val c.x1 - val c.x0)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hdx_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hdx_pos).mpr (by linarith)
      have hx_eq : x - val c.x0 = θ * (val c.x1 - val c.x0) := by
        dsimp only [θ]; field_simp [hdx_pos.ne']
      have hval_dx : val dx = val c.x1 - val c.x0 := by dsimp only [dx]; unfold val; push_cast; ring
      have hlr1_ge : val lr0 + val slopeHi * (val c.x1 - val c.x0) ≤ val lr1 := by
        have hveq : val lr1 = val lr0 + val (up slopeHi dx) := by dsimp only [lr1]; unfold val; push_cast; ring
        rw [hveq, ← hval_dx]; linarith [le_val_up slopeHi dx]
      have hg1_le : val g1 ≤ val g0 + val gp * (val c.x1 - val c.x0) := by
        have hveq : val g1 = val g0 + val (dn gp dx) := by dsimp only [g1]; unfold val; push_cast; ring
        rw [hveq, ← hval_dx]; linarith [val_dn_le gp dx]
      have hlr_conv : log (Balance.radius x) ≤ (1 - θ) * val lr0 + θ * val lr1 := by
        rw [hx_eq] at hlr_lin; nlinarith
      have hg_conv : (1 - θ) * val g0 + θ * val g1 ≤ TwoEnds.gain x := by
        rw [hx_eq] at hgain_lin; nlinarith
      have hv1_0 := support_le_vInterp v1_convex hs1_0 hb hp0 hp1
      have hv1_1 := support_le_vInterp v1_convex hs1_1 hb hp0 hp1
      have hv88_0 := support_le_vInterp v88_convex hs88_0 hb hp0 hp1
      have hv88_1 := support_le_vInterp v88_convex hs88_1 hb hp0 hp1
      norm_num at hv1_0 hv1_1 hv88_0 hv88_1
      constructor
      · have h1 : p * log (Balance.radius x) - TwoEnds.gain x ≤
            (1 - θ) * (p * val lr0 - val g0) + θ * (p * val lr1 - val g1) := by nlinarith
        nlinarith
      · have h1 : (22 / 25) * p * log (Balance.radius x) - TwoEnds.gain x ≤
            (1 - θ) * ((22 / 25) * p * val lr0 - val g0) + θ * ((22 / 25) * p * val lr1 - val g1) := by nlinarith
        nlinarith
    · -- Tail `x ≥ 40`
      have hg := gain_large_x hx40
      have hrad_le_x : Balance.radius x ≤ x := by
        unfold Balance.radius; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hlr : log (Balance.radius x) ≤ log x :=
        Real.log_le_log (by unfold Balance.radius; positivity) hrad_le_x
      have hlog40_le : log 40 ≤ log x := Real.log_le_log (by norm_num) hx40
      have hfl40 := fastLog_sound (by decide : 0 < 40) (by decide : 0 < 1)
      norm_num at hfl40
      have hval_g40 : val (2 * (fastLogLo 40 1 - 1578000000000)) = 2 * (val (fastLogLo 40 1) - 1578 / 1000) := by
        unfold val; norm_num [U, Fixed.unit]; ring
      have hv1 := support_le_vInterp v1_convex ht1_hi hb hp0 hp1
      have hv88 := support_le_vInterp v88_convex ht88_hi hb hp0 hp1
      norm_num at hv1 hv88
      rw [hval_g40] at hv1 hv88
      constructor
      · have hdec : p * log x - 2 * log x ≤ p * log 40 - 2 * log 40 := by nlinarith
        nlinarith [hfl40.1, hfl40.2]
      · have hdec : (22 / 25) * p * log x - 2 * log x ≤ (22 / 25) * p * log 40 - 2 * log 40 := by nlinarith
        nlinarith [hfl40.1, hfl40.2]

end ConvexSupportCert

section BinTreeCert

def GTree.rootVal : GTree → ℤ × ℤ
  | .leaf g1 g88 => (g1, g88)
  | .node _ _ g1 g88 _ _ => (g1, g88)

/-- Verifies a single bin `b ∈ {0..239}`: Gibbs-midpoint bounds on `G1`/`G88`, `psi` lower bound,
and `G1 ≤ c(a_b)` (`small_shares`). -/
def checkBin (b : ℕ) (g1 g88 : ℤ) : Bool :=
  let aNum : ℤ := 256 + 16 * b
  let cNum : ℤ := 256 + 16 * (b + 1)
  let mNum : ℕ := 264 + 16 * b
  let lmLo := fastLogLo mNum 4096
  let l1mLo := fastLogLo (4096 - mNum) 4096
  let v1a := v1Tree.get b
  let v1c := v1Tree.get (b + 1)
  let v88a := v88Tree.get b
  let v88c := v88Tree.get (b + 1)
  let psiLo := edgePsiTree.get b
  let l1aLo := fastLogLo (4096 - aNum.toNat) 4096
  let lhalfHi := fastLogHi (8192 - aNum.toNat) 8192
  decide (
    -aNum * lmLo - (4096 - aNum) * l1mLo + 8192 * v1a ≤ 2 * aNum * g1 ∧
    -cNum * lmLo - (4096 - cNum) * l1mLo + 8192 * v1c ≤ 2 * cNum * g1 ∧
    -aNum * lmLo - (4096 - aNum) * l1mLo + 8192 * v88a ≤ 2 * aNum * g88 ∧
    -cNum * lmLo - (4096 - cNum) * l1mLo + 8192 * v88c ≤ 2 * cNum * g88 ∧
    0 ≤ psiLo ∧
    psiLo ≤ ((4096 - aNum) * l1aLo - (8192 - aNum) * lhalfHi) / (3 * aNum) ∧
    g1 ≤ log2Lo / 3 + psiLo / 2)

/-- Structural segment-tree validity + per-leaf `checkBin` verification! -/
def GTree.checkAll (lo hi : ℕ) : GTree → Bool
  | .leaf g1 g88 => decide (lo == hi) && checkBin lo g1 g88
  | .node a b g1 g88 l r =>
      let mid := (lo + hi) / 2
      decide (a == lo ∧ b == hi ∧ lo < hi ∧
        g1 == max l.rootVal.1 r.rootVal.1 ∧ g88 == max l.rootVal.2 r.rootVal.2) &&
      l.checkAll lo mid && r.checkAll (mid + 1) hi

theorem binTree_cert :
    edgeGTree.checkAll 0 239 = true ∧
    (edgeGTree.rangeMax 0 0).1 ≤ 0 := by
  decide +kernel

/-- Gibbs's inequality: `H(p) ≤ -p log m - (1 - p) log (1 - m)` for `p, m ∈ (0, 1)`. -/
lemma binH_le_tangent {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    TwoEnds.binH p ≤ -p * log m - (1 - p) * log (1 - m) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm0 hp0)) hp0.le
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - m) (by linarith : 0 < 1 - p))) (by linarith : 0 ≤ 1 - p)
  rw [Real.log_div hm0.ne' hp0.ne'] at h1
  rw [Real.log_div (by linarith : 1 - m ≠ 0) (by linarith : 1 - p ≠ 0)] at h2
  have hsum : p * (m / p - 1) + (1 - p) * ((1 - m) / (1 - p) - 1) = 0 := by
    field_simp [hp0.ne', (by linarith : 1 - p ≠ 0)]; ring
  unfold TwoEnds.binH
  linarith

lemma checkBin_sound {b : ℕ} (hb : b < 240) {g1 g88 : ℤ} (hchk : checkBin b g1 g88 = true) :
    (∀ {p x : ℝ}, pGrid b ≤ p → p ≤ pGrid (b + 1) → p < 1 → 0 < x →
      gScore 1 p x ≤ val g1 ∧ gScore (22 / 25) p x ≤ val g88) ∧
    val (edgePsiTree.get b) ≤ TwoEnds.psi (pGrid b) ∧
    val g1 ≤ TwoEnds.cFn (pGrid b) := by
  simp only [checkBin, decide_eq_true_eq] at hchk
  obtain ⟨hg1a, hg1c, hg88a, hg88c, hpsi_nn, hpsi_le, hsmall⟩ := hchk
  set aNum : ℤ := 256 + 16 * b
  set cNum : ℤ := 256 + 16 * (b + 1)
  set mNum : ℕ := 264 + 16 * b
  have hm0 : 0 < mNum := by omega
  have h1m0 : 0 < 4096 - mNum := by omega
  have ha_pos : (0 : ℝ) < aNum := by dsimp only [aNum]; positivity
  have hc_pos : (0 : ℝ) < cNum := by dsimp only [cNum]; positivity
  have hm_r : (mNum : ℝ) / 4096 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_lt_one (by norm_num)]; exact_mod_cast (by omega : mNum < 4096)
  have hlm : val (fastLogLo mNum 4096) ≤ log ((mNum : ℝ) / 4096) := by
    have h := (fastLog_sound hm0 (by decide : 0 < 4096)).1; norm_num at h; exact h
  have hl1m : val (fastLogLo (4096 - mNum) 4096) ≤ log (1 - (mNum : ℝ) / 4096) := by
    have h := (fastLog_sound h1m0 (by decide : 0 < 4096)).1
    norm_num at h
    have hcast : ((4096 - mNum : ℕ) : ℝ) / 4096 = 1 - (mNum : ℝ) / 4096 := by
      have : ((4096 - mNum : ℕ) : ℝ) = 4096 - (mNum : ℝ) := by
        rw [Nat.cast_sub (by omega : mNum ≤ 4096)]; norm_num
      rw [this]; ring
    rwa [hcast] at h
  -- Helper turning endpoint integer inequalities into affine-ratio bound on `[pGrid b, pGrid (b + 1)]`
  have hbin_of_end : ∀ {V : VTree} {g : ℤ},
      -aNum * fastLogLo mNum 4096 - (4096 - aNum) * fastLogLo (4096 - mNum) 4096 + 8192 * V.get b ≤ 2 * aNum * g →
      -cNum * fastLogLo mNum 4096 - (4096 - cNum) * fastLogLo (4096 - mNum) 4096 + 8192 * V.get (b + 1) ≤ 2 * cNum * g →
      ∀ {p : ℝ}, pGrid b ≤ p → p ≤ pGrid (b + 1) → p < 1 →
        (TwoEnds.binH p / 2 + vInterp V b p) / p ≤ val g := by
    intro V g hEa hEc p hp0 hp1 hp_lt
    have hp_pos : 0 < p := lt_of_lt_of_le (by unfold pGrid; positivity) hp0
    have hgibbs := binH_le_tangent hp_pos hp_lt hm_r.1 hm_r.2
    -- Convert `hEa` and `hEc` to real endpoint bounds for `L(p) = (-p*log m - (1-p)*log(1-m))/2 + vInterp V b p`
    have hLa : (-pGrid b * log ((mNum : ℝ) / 4096) - (1 - pGrid b) * log (1 - (mNum : ℝ) / 4096)) / 2 +
        val (V.get b) ≤ val g * pGrid b := by
      have h1 : ((-aNum * fastLogLo mNum 4096 - (4096 - aNum) * fastLogLo (4096 - mNum) 4096 + 8192 * V.get b : ℤ) : ℝ) ≤
          ((2 * aNum * g : ℤ) : ℝ) := by exact_mod_cast hEa
      push_cast at h1
      have h2 : (-((aNum : ℝ) / 4096) * val (fastLogLo mNum 4096) - (1 - (aNum : ℝ) / 4096) * val (fastLogLo (4096 - mNum) 4096)) / 2 +
          val (V.get b) ≤ val g * ((aNum : ℝ) / 4096) := by
        unfold val
        have hu : (0 : ℝ) < U := Fixed.unit_pos
        have hmul : (((-((aNum : ℝ) / 4096) * ((fastLogLo mNum 4096 : ℝ) / U) -
            (1 - (aNum : ℝ) / 4096) * ((fastLogLo (4096 - mNum) 4096 : ℝ) / U)) / 2 +
            (V.get b : ℝ) / U) * (8192 * U)) ≤ ((g : ℝ) / U * ((aNum : ℝ) / 4096)) * (8192 * U) := by
          field_simp [hu.ne']; linarith
        exact le_of_mul_le_mul_right hmul (by positivity)
      have ha_eq : pGrid b = (aNum : ℝ) / 4096 := by unfold pGrid; dsimp only [aNum]; push_cast; ring
      rw [ha_eq]
      have h1a : 0 ≤ 1 - (aNum : ℝ) / 4096 := by
        dsimp only [aNum]; rw [sub_nonneg, div_le_one (by norm_num)]; exact_mod_cast (by omega : 256 + 16 * b ≤ 4096)
      nlinarith
    have hLc : (-pGrid (b + 1) * log ((mNum : ℝ) / 4096) - (1 - pGrid (b + 1)) * log (1 - (mNum : ℝ) / 4096)) / 2 +
        val (V.get (b + 1)) ≤ val g * pGrid (b + 1) := by
      have h1 : ((-cNum * fastLogLo mNum 4096 - (4096 - cNum) * fastLogLo (4096 - mNum) 4096 + 8192 * V.get (b + 1) : ℤ) : ℝ) ≤
          ((2 * cNum * g : ℤ) : ℝ) := by exact_mod_cast hEc
      push_cast at h1
      have h2 : (-((cNum : ℝ) / 4096) * val (fastLogLo mNum 4096) - (1 - (cNum : ℝ) / 4096) * val (fastLogLo (4096 - mNum) 4096)) / 2 +
          val (V.get (b + 1)) ≤ val g * ((cNum : ℝ) / 4096) := by
        unfold val
        have hu : (0 : ℝ) < U := Fixed.unit_pos
        have hmul : (((-((cNum : ℝ) / 4096) * ((fastLogLo mNum 4096 : ℝ) / U) -
            (1 - (cNum : ℝ) / 4096) * ((fastLogLo (4096 - mNum) 4096 : ℝ) / U)) / 2 +
            (V.get (b + 1) : ℝ) / U) * (8192 * U)) ≤ ((g : ℝ) / U * ((cNum : ℝ) / 4096)) * (8192 * U) := by
          field_simp [hu.ne']; linarith
        exact le_of_mul_le_mul_right hmul (by positivity)
      have hc_eq : pGrid (b + 1) = (cNum : ℝ) / 4096 := by unfold pGrid; dsimp only [cNum]; push_cast; ring
      rw [hc_eq]
      have h1c : 0 ≤ 1 - (cNum : ℝ) / 4096 := by
        dsimp only [cNum]; rw [sub_nonneg, div_le_one (by norm_num)]; exact_mod_cast (by omega : 256 + 16 * (b + 1) ≤ 4096)
      nlinarith
    set t := (p - pGrid b) * 256
    have hp_gap : pGrid (b + 1) - pGrid b = 1 / 256 := by unfold pGrid; push_cast; ring
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht1 : t ≤ 1 := by dsimp only [t]; linarith
    have hp_eq : p = (1 - t) * pGrid b + t * pGrid (b + 1) := by
      dsimp only [t]; rw [show pGrid (b + 1) = pGrid b + 1 / 256 by linarith [hp_gap]]; ring
    have hL_p : (-p * log ((mNum : ℝ) / 4096) - (1 - p) * log (1 - (mNum : ℝ) / 4096)) / 2 + vInterp V b p ≤
        val g * p := by
      unfold vInterp
      have hlin : (-p * log ((mNum : ℝ) / 4096) - (1 - p) * log (1 - (mNum : ℝ) / 4096)) / 2 +
          ((1 - t) * val (V.get b) + t * val (V.get (b + 1))) =
          (1 - t) * ((-pGrid b * log ((mNum : ℝ) / 4096) - (1 - pGrid b) * log (1 - (mNum : ℝ) / 4096)) / 2 + val (V.get b)) +
          t * ((-pGrid (b + 1) * log ((mNum : ℝ) / 4096) - (1 - pGrid (b + 1)) * log (1 - (mNum : ℝ) / 4096)) / 2 + val (V.get (b + 1))) := by
        conv_lhs => rw [hp_eq]
        ring
      have hmul_rhs : (1 - t) * (val g * pGrid b) + t * (val g * pGrid (b + 1)) = val g * p := by
        conv_rhs => rw [hp_eq]
        ring
      dsimp only [t] at hlin hmul_rhs ht0 ht1 ⊢
      rw [hlin]
      nlinarith
    rw [div_le_iff₀ hp_pos]
    linarith
  -- Part 2: `val (edgePsiTree.get b) ≤ TwoEnds.psi (pGrid b)`
  have hpsi_bnd : val (edgePsiTree.get b) ≤ TwoEnds.psi (pGrid b) := by
    have ha_toNat : aNum.toNat = 256 + 16 * b := by dsimp only [aNum]; omega
    have h1a_pos : 0 < 4096 - aNum.toNat := by omega
    have hhalf_pos : 0 < 8192 - aNum.toNat := by omega
    have hl1a := (fastLog_sound h1a_pos (by decide : 0 < 4096)).1
    have hlhalf := (fastLog_sound hhalf_pos (by decide : 0 < 8192)).2
    norm_num at hl1a hlhalf
    have hcast1 : ((4096 - aNum.toNat : ℕ) : ℝ) / 4096 = 1 - pGrid b := by
      unfold pGrid; rw [ha_toNat, Nat.cast_sub (by omega : 256 + 16 * b ≤ 4096)]; push_cast; ring
    have hcast2 : ((8192 - aNum.toNat : ℕ) : ℝ) / 8192 = 1 - pGrid b / 2 := by
      unfold pGrid; rw [ha_toNat, Nat.cast_sub (by omega : 256 + 16 * b ≤ 8192)]; push_cast; ring
    rw [hcast1] at hl1a
    rw [hcast2] at hlhalf
    have h3a_pos : 0 < 3 * aNum := by dsimp only [aNum]; omega
    have hdiv := (Fixed.val_le.mpr hpsi_le).trans (val_floor_div_le _ h3a_pos)
    have hveq : val ((4096 - aNum) * fastLogLo (4096 - aNum.toNat) 4096 -
          (8192 - aNum) * fastLogHi (8192 - aNum.toNat) 8192) / ((3 * aNum : ℤ) : ℝ) =
        ((1 - pGrid b) * val (fastLogLo (4096 - aNum.toNat) 4096) -
          2 * (1 - pGrid b / 2) * val (fastLogHi (8192 - aNum.toNat) 8192)) / (3 * pGrid b) := by
      unfold pGrid val; dsimp only [aNum]; push_cast
      have hne : (256 + 16 * (b : ℝ)) ≠ 0 := by positivity
      field_simp [Fixed.unit_pos.ne', hne]; ring
    rw [hveq] at hdiv
    refine hdiv.trans ?_
    unfold TwoEnds.psi
    have hp_pos : 0 < pGrid b := by unfold pGrid; positivity
    have h1p : 0 ≤ 1 - pGrid b := by
      unfold pGrid; rw [sub_nonneg, div_le_one (by norm_num)]; exact_mod_cast (by omega : 256 + 16 * b ≤ 4096)
    have h1p2 : 0 ≤ 1 - pGrid b / 2 := by linarith
    exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  -- Part 3: `val g1 ≤ TwoEnds.cFn (pGrid b)`
  have hc_bnd : val g1 ≤ TwoEnds.cFn (pGrid b) := by
    have h1 := Fixed.val_le.mpr hsmall
    have hveq : val (log2Lo / 3 + edgePsiTree.get b / 2) =
        val (log2Lo / 3) + val (edgePsiTree.get b / 2) := by unfold val; push_cast; ring
    rw [hveq] at h1
    have hl2 : val (log2Lo / 3) ≤ log 2 / 3 :=
      (val_floor_div_le log2Lo (by norm_num : (0 : ℤ) < 3)).trans (by norm_num; linarith [log2_bounds.1])
    have hp2 : val (edgePsiTree.get b / 2) ≤ TwoEnds.psi (pGrid b) / 2 :=
      (val_floor_div_le _ (by norm_num : (0 : ℤ) < 2)).trans (by norm_num; linarith)
    unfold TwoEnds.cFn
    linarith
  refine ⟨?_, hpsi_bnd, hc_bnd⟩
  intro p x hp0 hp1 hp_lt hx
  have hp_pos : 0 < p := lt_of_lt_of_le (by unfold pGrid; positivity) hp0
  obtain ⟨he1, he88⟩ := envelope_bound hx hb hp0 hp1
  have hb1 := hbin_of_end hg1a hg1c hp0 hp1 hp_lt
  have hb88 := hbin_of_end hg88a hg88c hp0 hp1 hp_lt
  constructor
  · have hrew : gScore 1 p x = (TwoEnds.binH p / 2 + (p * log (Balance.radius x) - TwoEnds.gain x)) / p := by
      unfold gScore; field_simp [hp_pos.ne']; ring
    rw [hrew]
    exact (div_le_div_of_nonneg_right (by linarith) hp_pos.le).trans hb1
  · have hrew : gScore (22 / 25) p x = (TwoEnds.binH p / 2 + ((22 / 25) * p * log (Balance.radius x) - TwoEnds.gain x)) / p := by
      unfold gScore; field_simp [hp_pos.ne']; ring
    rw [hrew]
    exact (div_le_div_of_nonneg_right (by linarith) hp_pos.le).trans hb88

/-- Structural induction on `GTree.checkAll` proving BOTH per-bin bounds and `rangeMax` soundness. -/
lemma GTree.checkAll_sound : ∀ {lo hi : ℕ} {t : GTree}, t.checkAll lo hi = true →
    ∀ k, lo ≤ k → k ≤ hi → ∃ g1 g88, checkBin k g1 g88 = true ∧
      g1 ≤ t.rootVal.1 ∧ g88 ≤ t.rootVal.2 ∧
      ∀ a b, a ≤ k → k ≤ b →
        g1 ≤ (t.rangeMax a b).1 ∧ g88 ≤ (t.rangeMax a b).2
  | lo, hi, .leaf g1 g88, h => by
    simp only [GTree.checkAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro k hlo hhi
    have hk : k = lo := by omega
    subst hk
    exact ⟨g1, g88, h.2, le_rfl, le_rfl, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
  | lo, hi, .node a0 b0 g1 g88 l r, h => by
    simp only [GTree.checkAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨ha0, hb0, hlt, hg1, hg88⟩, hl⟩, hr⟩ := h
    subst a0 b0
    set mid := (lo + hi) / 2
    have ihl := GTree.checkAll_sound hl
    have ihr := GTree.checkAll_sound hr
    intro k hlo hhi
    rcases le_or_gt k mid with hk_l | hk_r
    · obtain ⟨v1, v88, hchk, hv1r, hv88r, hrm⟩ := ihl k hlo hk_l
      refine ⟨v1, v88, hchk, hv1r.trans (by rw [hg1]; exact le_max_left _ _),
        hv88r.trans (by rw [hg88]; exact le_max_left _ _), ?_⟩
      intro a b hak hkb
      unfold GTree.rangeMax
      by_cases hcov : (decide (a ≤ lo) && decide (hi ≤ b)) = true
      · rw [ite_eq_left hcov]
        exact ⟨hv1r.trans (by rw [hg1]; exact le_max_left _ _),
          hv88r.trans (by rw [hg88]; exact le_max_left _ _)⟩
      · rw [ite_eq_right hcov]
        by_cases hbm : b ≤ mid
        · rw [ite_eq_left hbm]
          exact hrm a b hak hkb
        · rw [ite_eq_right hbm]
          have hma : ¬ mid < a := by omega
          rw [ite_eq_right hma]
          obtain ⟨hl1, hl88⟩ := hrm a b hak hkb
          exact ⟨hl1.trans (le_max_left _ _), hl88.trans (le_max_left _ _)⟩
    · obtain ⟨v1, v88, hchk, hv1r, hv88r, hrm⟩ := ihr k (by omega) hhi
      refine ⟨v1, v88, hchk, hv1r.trans (by rw [hg1]; exact le_max_right _ _),
        hv88r.trans (by rw [hg88]; exact le_max_right _ _), ?_⟩
      intro a b hak hkb
      unfold GTree.rangeMax
      by_cases hcov : (decide (a ≤ lo) && decide (hi ≤ b)) = true
      · rw [ite_eq_left hcov]
        exact ⟨hv1r.trans (by rw [hg1]; exact le_max_right _ _),
          hv88r.trans (by rw [hg88]; exact le_max_right _ _)⟩
      · rw [ite_eq_right hcov]
        have hbm : ¬ b ≤ mid := by omega
        rw [ite_eq_right hbm]
        by_cases hma : mid < a
        · rw [ite_eq_left hma]
          exact hrm a b hak hkb
        · rw [ite_eq_right hma]
          obtain ⟨hr1, hr88⟩ := hrm a b hak hkb
          exact ⟨hr1.trans (le_max_right _ _), hr88.trans (le_max_right _ _)⟩

lemma gScore_le_GTree {p x : ℝ} {a b : ℕ}
    (hp0 : pGrid a ≤ p) (hp1 : p ≤ pGrid (b + 1)) (hp_lt : p < 1)
    (hab : a ≤ b) (hb : b < 240) (hx : 0 < x) :
    gScore 1 p x ≤ val (edgeGTree.rangeMax a b).1 ∧
    gScore (22 / 25) p x ≤ val (edgeGTree.rangeMax a b).2 := by
  -- Find the bin `k ∈ [a, b]` containing `p`
  have hex : ∃ k, a ≤ k ∧ k ≤ b ∧ pGrid k ≤ p ∧ p ≤ pGrid (k + 1) := by
    have haux : ∀ d, a + d ≤ b → p ≤ pGrid (a + d + 1) →
        ∃ k, a ≤ k ∧ k ≤ a + d ∧ pGrid k ≤ p ∧ p ≤ pGrid (k + 1) := by
      intro d
      induction d with
      | zero => intro _ hp'; exact ⟨a, le_rfl, le_rfl, hp0, by simpa using hp'⟩
      | succ d ih =>
        intro hle hp'
        rcases le_total p (pGrid (a + d + 1)) with hpl | hpr
        · obtain ⟨k, hk1, hk2, hkp0, hkp1⟩ := ih (by omega) hpl
          exact ⟨k, hk1, by omega, hkp0, hkp1⟩
        · exact ⟨a + d + 1, by omega, le_rfl, hpr, hp'⟩
    obtain ⟨k, hk1, hk2, hkp0, hkp1⟩ := haux (b - a) (by omega) (by rwa [show a + (b - a) = b by omega])
    exact ⟨k, hk1, by omega, hkp0, hkp1⟩
  obtain ⟨k, hak, hkb, hkp0, hkp1⟩ := hex
  obtain ⟨g1, g88, hchk, _, _, hrm⟩ := GTree.checkAll_sound binTree_cert.1 k (Nat.zero_le k) (by omega)
  obtain ⟨hs1, hs88⟩ := (checkBin_sound (by omega) hchk).1 hkp0 hkp1 hp_lt hx
  obtain ⟨hr1, hr88⟩ := hrm a b hak hkb
  exact ⟨hs1.trans (Fixed.val_le.mpr hr1), hs88.trans (Fixed.val_le.mpr hr88)⟩

/-- Monotonicity of `TwoEnds.psi` on `(0, 1)` via `psi'(p) = log((1 - p/2)^2 / (1 - p)) / (3 p^2) > 0`. -/
lemma psi_mono {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ < 1) :
    TwoEnds.psi p₁ ≤ TwoEnds.psi p₂ := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt TwoEnds.psi (log ((1 - u / 2) ^ 2 / (1 - u)) / (3 * u ^ 2)) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1u2 : 0 < 1 - u / 2 := by linarith [hu.2]
    have h2u : 2 - u ≠ 0 := by linarith [hu.2]
    have hid := hasDerivAt_id' u
    have hd1 : HasDerivAt (fun t : ℝ => (1 - t) * log (1 - t)) (-log (1 - u) - 1) u := by
      have ha := (hasDerivAt_const u (1 : ℝ)).sub hid
      convert ha.mul (ha.log h1u.ne') using 1
      dsimp only [Pi.sub_apply]; field_simp [h1u.ne']; ring
    have hd2 : HasDerivAt (fun t : ℝ => 2 * (1 - t / 2) * log (1 - t / 2)) (-log (1 - u / 2) - 1) u := by
      have ha : HasDerivAt (fun t : ℝ => 1 - t / 2) (-(1 / 2)) u := by
        convert (hasDerivAt_const u (1 : ℝ)).sub (hid.div_const 2) using 1; ring
      have hb := (ha.const_mul 2).mul (ha.log h1u2.ne')
      convert hb using 1
      field_simp [h1u2.ne', h2u]; ring
    have hdnum : HasDerivAt (fun t : ℝ => (1 - t) * log (1 - t) - 2 * (1 - t / 2) * log (1 - t / 2))
        (log (1 - u / 2) - log (1 - u)) u := by
      convert hd1.sub hd2 using 1; ring
    have hd := hdnum.div (hid.const_mul 3) (by positivity)
    convert hd using 1
    · funext t; simp [TwoEnds.psi]
    · have hlog : log ((1 - u / 2) ^ 2 / (1 - u)) = 2 * log (1 - u / 2) - log (1 - u) := by
        rw [Real.log_div (pow_ne_zero 2 h1u2.ne') h1u.ne', Real.log_pow]; norm_num
      rw [hlog]; field_simp [hu0.ne']; ring
  have hmono : MonotoneOn TwoEnds.psi (Set.Icc p₁ p₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc p₁ p₂)
      (fun u hu => (hderiv u ⟨lt_of_lt_of_le h1 hu.1, lt_of_le_of_lt hu.2 h2⟩).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u ⟨lt_of_lt_of_le h1 (interior_subset hu).1,
        lt_of_le_of_lt (interior_subset hu).2 h2⟩).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le h1 (interior_subset hu).1, lt_of_le_of_lt (interior_subset hu).2 h2⟩
        rw [(hderiv u hu').deriv]
        have hgt1 : 1 ≤ (1 - u / 2) ^ 2 / (1 - u) := by
          rw [one_le_div (by linarith [hu'.2])]; nlinarith [hu'.1]
        exact div_nonneg (Real.log_nonneg hgt1) (by positivity))
  exact hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

lemma psi_ge_edgePsiTree {p : ℝ} {b : ℕ} (hb : b < 240)
    (hp0 : pGrid b ≤ p) (hp1 : p < 1) :
    val (edgePsiTree.get b) ≤ TwoEnds.psi p := by
  obtain ⟨_, _, hchk, _, _, _⟩ := GTree.checkAll_sound binTree_cert.1 b (Nat.zero_le b) (by omega)
  have hbase := (checkBin_sound hb hchk).2.1
  have hpg_pos : 0 < pGrid b := by unfold pGrid; positivity
  exact hbase.trans (psi_mono hpg_pos hp0 hp1)

lemma Ffn_mono_p {p₁ p₂ s : ℝ} (h1 : 0 < p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    TwoEnds.Ffn p₁ s ≤ TwoEnds.Ffn p₂ s := by
  have hpsi := psi_mono h1 h12 h2
  unfold TwoEnds.Ffn TwoEnds.cFn
  split_ifs with hs
  · linarith
  · push Not at hs
    have hcoeff : 0 ≤ (2 * s - 1 / 2) * (1 - s) := mul_nonneg (by linarith) (by linarith)
    refine div_le_div_of_nonneg_right ?_ hs0.le
    nlinarith

lemma Ffn_anti_s {p s₁ s₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (_hs0 : 0 < s₁) (hs12 : s₁ ≤ s₂) (hs2 : s₂ ≤ 1) :
    TwoEnds.Ffn p s₂ ≤ TwoEnds.Ffn p s₁ := by
  have hpsi_nn : 0 ≤ TwoEnds.psi p := TwoEnds.psi_nonneg hp0 hp1
  -- Auxiliary smooth formula on `(1/2, 1]`
  let G : ℝ → ℝ := fun s =>
    (TwoEnds.binH s / 3 + 2 * s * (1 - s) * TwoEnds.psi p - (1 - s) * TwoEnds.cFn p) / s
  have hG_half : G (1 / 2) = TwoEnds.cFn p := by
    dsimp only [G]; unfold TwoEnds.binH TwoEnds.cFn
    have hlog : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, Real.log_inv]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, hlog]; ring
  have hG_one : G 1 = 0 := by dsimp only [G]; unfold TwoEnds.binH; simp
  have hG_eq : ∀ s : ℝ, 1 / 2 < s → TwoEnds.Ffn p s = G s := fun s hs => by
    unfold TwoEnds.Ffn; rw [ite_eq_right (not_le.mpr hs)]
  have hG_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G ((log (1 - s) + log 2 + (3 / 2 - 6 * s ^ 2) * TwoEnds.psi p) / (3 * s ^ 2)) s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hid := hasDerivAt_id' s
    have hdH : HasDerivAt TwoEnds.binH (log (1 - s) - log s) s := by
      have h1 := hid.neg.mul (hid.log hs_pos.ne')
      have ha := (hasDerivAt_const s (1 : ℝ)).sub hid
      have h2 := ha.mul (ha.log h1s.ne')
      convert h1.sub h2 using 1
      · funext t; simp [TwoEnds.binH]
      · dsimp only [Pi.neg_apply, Pi.sub_apply]; field_simp [hs_pos.ne', h1s.ne']; ring
    have hdnum : HasDerivAt (fun t : ℝ => TwoEnds.binH t / 3 + 2 * t * (1 - t) * TwoEnds.psi p - (1 - t) * TwoEnds.cFn p)
        ((log (1 - s) - log s) / 3 + (2 - 4 * s) * TwoEnds.psi p + TwoEnds.cFn p) s := by
      have h1 := hdH.div_const 3
      have h2 := (((hid.const_mul 2).mul ((hasDerivAt_const s (1 : ℝ)).sub hid)).mul_const (TwoEnds.psi p))
      have h3 := ((hasDerivAt_const s (1 : ℝ)).sub hid).mul_const (TwoEnds.cFn p)
      convert (h1.add h2).sub h3 using 1
      dsimp only [Pi.sub_apply]; ring
    have hd := hdnum.div hid hs_pos.ne'
    convert hd using 1
    unfold TwoEnds.binH TwoEnds.cFn
    field_simp [hs_pos.ne']; ring
  have hG_nonneg : ∀ s, 1 / 2 ≤ s → s ≤ 1 → 0 ≤ G s := by
    intro s hs1 hs2'
    rcases hs2'.eq_or_lt with rfl | hs_lt
    · rw [hG_one]
    · have hs_pos : 0 < s := by linarith
      have h1s : 0 < 1 - s := by linarith
      have hch := TwoEnds.neg_mul_log_chord (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hs1 hs2'
      have hlog12 : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, Real.log_inv]
      rw [hlog12] at hch
      have h1 : (1 - s) * log 2 ≤ -s * log s := by convert hch using 1; ring
      have h2 : 0 ≤ -(1 - s) * log (1 - s) := by
        have : log (1 - s) ≤ 0 := Real.log_nonpos h1s.le (by linarith)
        nlinarith
      have hH : (1 - s) * log 2 ≤ TwoEnds.binH s := by unfold TwoEnds.binH; linarith
      dsimp only [G]; unfold TwoEnds.cFn
      refine div_nonneg ?_ hs_pos.le
      have hpsi_term : 0 ≤ (2 * s - 1 / 2) * (1 - s) * TwoEnds.psi p :=
        mul_nonneg (mul_nonneg (by linarith) h1s.le) hpsi_nn
      linarith
  have hG_anti_lt : ∀ {a b : ℝ}, 1 / 2 ≤ a → a ≤ b → b < 1 → G b ≤ G a := by
    intro a b ha hab hb
    have hanti : AntitoneOn G (Set.Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (fun s hs => (hG_deriv s ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hb⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hG_deriv s ⟨by linarith [(interior_subset hs).1],
          lt_of_le_of_lt (interior_subset hs).2 hb⟩).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have hs_gt : 1 / 2 ≤ s := ha.trans hs'.1
          have hs_lt : s < 1 := lt_of_le_of_lt hs'.2 hb
          rw [(hG_deriv s ⟨by linarith, hs_lt⟩).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
          have hlog : log (1 - s) + log 2 ≤ 0 := by
            have hmul : (1 - s) * 2 ≤ 1 := by linarith
            rw [← Real.log_mul (by linarith) (by norm_num)]
            exact Real.log_nonpos (by linarith) hmul
          have hquad : 3 / 2 - 6 * s ^ 2 ≤ 0 := by nlinarith
          nlinarith)
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hG_anti : ∀ {a b : ℝ}, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → G b ≤ G a := by
    intro a b ha hab hb
    rcases hb.eq_or_lt with rfl | hb_lt
    · rw [hG_one]; exact hG_nonneg a ha hab
    · exact hG_anti_lt ha hab hb_lt
  rcases le_or_gt s₁ (1 / 2) with hs1_le | hs1_gt
  · rcases le_or_gt s₂ (1 / 2) with hs2_le | hs2_gt
    · unfold TwoEnds.Ffn; rw [ite_eq_left hs1_le, ite_eq_left hs2_le]
    · unfold TwoEnds.Ffn; rw [ite_eq_left hs1_le, ite_eq_right (not_le.mpr hs2_gt)]
      have h := hG_anti le_rfl hs2_gt.le hs2
      rwa [hG_half] at h
  · have hs2_gt : 1 / 2 < s₂ := lt_of_lt_of_le hs1_gt hs12
    rw [hG_eq s₁ hs1_gt, hG_eq s₂ hs2_gt]
    exact hG_anti hs1_gt.le hs12 hs2

lemma Ffn_nonneg {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    0 ≤ TwoEnds.Ffn p s := by
  have h := Ffn_anti_s hp0 hp1 hs0 hs1 le_rfl
  have h1 : TwoEnds.Ffn p 1 = 0 := by unfold TwoEnds.Ffn TwoEnds.binH; norm_num
  rwa [h1] at h

/-- Key exterior bound: for `0 < p ≤ 1/16` and ALL `x > 0`, `gScore 1 p x ≤ 0`. -/
lemma gScore_le_zero_of_le_inv16 {p x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 16) (hx : 0 < x) :
    gScore 1 p x ≤ 0 := by
  set r := Balance.radius x
  have hr_pos : 0 < r := by dsimp only [r]; unfold Balance.radius; positivity
  have hp_lt : p < 1 := by linarith
  suffices hnum : p * log r + TwoEnds.binH p / 2 - TwoEnds.gain x ≤ 0 by
    unfold gScore; rw [one_mul]
    have heq : log r + (TwoEnds.binH p / 2 - TwoEnds.gain x) / p =
        (p * log r + TwoEnds.binH p / 2 - TwoEnds.gain x) / p := by field_simp [hp0.ne']; ring
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg hnum hp0.le
  rcases le_total r (1 / 3) with hr_le | hr_ge
  · -- `r ≤ 1/3`: Gibbs's inequality `binH p + 2 p log r ≤ log (1 + r^2) ≤ 2 gain x`!
    have hcold := cold_gain hx hr_le
    set q := r ^ 2 / (1 + r ^ 2)
    have hq0 : 0 < q := by dsimp only [q]; positivity
    have h1q : 1 - q = 1 / (1 + r ^ 2) := by dsimp only [q]; field_simp [(by positivity : 1 + r ^ 2 ≠ 0)]; ring
    have hq1 : q < 1 := by linarith [show (0 : ℝ) < 1 / (1 + r ^ 2) by positivity]
    have hgibbs := binH_le_tangent hp0 hp_lt hq0 hq1
    have hlogq : log q = 2 * log r - log (1 + r ^ 2) := by
      dsimp only [q]; rw [Real.log_div (pow_ne_zero 2 hr_pos.ne') (by positivity), Real.log_pow]; norm_num
    have hlog1q : log (1 - q) = -log (1 + r ^ 2) := by
      rw [h1q, one_div, Real.log_inv]
    rw [hlogq, hlog1q] at hgibbs
    linarith
  · -- `r ≥ 1/3`: `u ↦ u * log r + binH u / 2` is strictly increasing on `(0, 1/16]`!
    let h : ℝ → ℝ := fun u => u * log r + TwoEnds.binH u / 2
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt h (log (r ^ 2 * (1 - u) / u) / 2) u := by
      intro u hu
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hid := hasDerivAt_id' u
      have hdH : HasDerivAt TwoEnds.binH (log (1 - u) - log u) u := by
        have h1 := hid.neg.mul (hid.log hu0.ne')
        have ha := (hasDerivAt_const u (1 : ℝ)).sub hid
        have h2 := ha.mul (ha.log h1u.ne')
        convert h1.sub h2 using 1
        · funext t; simp [TwoEnds.binH]
        · dsimp only [Pi.neg_apply, Pi.sub_apply]; field_simp [hu0.ne', h1u.ne']; ring
      convert (hid.mul_const (log r)).add (hdH.div_const 2) using 1
      have hlog : log (r ^ 2 * (1 - u) / u) = 2 * log r + log (1 - u) - log u := by
        rw [Real.log_div (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') h1u.ne') hu0.ne',
          Real.log_mul (pow_ne_zero 2 hr_pos.ne') h1u.ne', Real.log_pow]; norm_num
      rw [hlog]; ring
    have hmono : MonotoneOn h (Set.Icc p (1 / 16)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun u hu => (hderiv u ⟨lt_of_lt_of_le hp0 hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv u ⟨lt_of_lt_of_le hp0 (interior_subset hu).1, by linarith [(interior_subset hu).2]⟩).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          have hu0 : 0 < u := lt_of_lt_of_le hp0 hu'.1
          rw [(hderiv u ⟨hu0, by linarith [hu'.2]⟩).deriv]
          have hgt1 : 1 ≤ r ^ 2 * (1 - u) / u := by
            rw [one_le_div hu0]; nlinarith [hu'.2]
          exact div_nonneg (Real.log_nonneg hgt1) (by norm_num))
    have hle16 : h p ≤ h (1 / 16) := hmono ⟨le_rfl, hp1⟩ ⟨hp1, le_rfl⟩ hp1
    have hbin0 := (gScore_le_GTree (a := 0) (b := 0)
      (by unfold pGrid; norm_num : pGrid 0 ≤ 1 / 16)
      (by unfold pGrid; norm_num : (1 : ℝ) / 16 ≤ pGrid 1)
      (by norm_num) le_rfl (by omega) hx).1
    have hG0 : val (edgeGTree.rangeMax 0 0).1 ≤ 0 := by
      simpa [Fixed.val_zero] using Fixed.val_le.mpr binTree_cert.2
    have hg16 : gScore 1 (1 / 16) x ≤ 0 := hbin0.trans hG0
    unfold gScore at hg16
    dsimp only [h] at hle16
    linarith

/-- Small-share bound: for `0 < p < 1`, `0 < s ≤ 1/2`, `x > 0`, `gScore 1 p x ≤ Ffn p s`. -/
lemma gScore_le_Ffn_of_small_share {p s x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hx : 0 < x) :
    gScore 1 p x ≤ TwoEnds.Ffn p s := by
  rcases le_or_gt p (1 / 16) with hp_le | hp_gt
  · exact (gScore_le_zero_of_le_inv16 hp0 hp_le hx).trans (Ffn_nonneg hp0 hp1 hs0 (by linarith))
  · -- Find bin `b < 240` with `pGrid b ≤ p ≤ pGrid (b + 1)`
    have hpg0 : pGrid 0 ≤ p := by unfold pGrid; norm_num; linarith
    have hpg240 : p ≤ pGrid 240 := by unfold pGrid; norm_num; linarith
    have hex : ∃ b < 240, pGrid b ≤ p ∧ p ≤ pGrid (b + 1) := by
      have haux : ∀ n ≤ 240, p ≤ pGrid n → ∃ b < n, pGrid b ≤ p ∧ p ≤ pGrid (b + 1) := by
        intro n
        induction n with
        | zero => intro _ hle; exfalso; unfold pGrid at hle; norm_num at hle; linarith
        | succ m ih =>
          intro hm hp'
          rcases le_total p (pGrid m) with hpl | hpr
          · rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · exfalso; unfold pGrid at hpl; norm_num at hpl; linarith
            · obtain ⟨b, hb, h1, h2⟩ := ih (by omega) hpl
              exact ⟨b, by omega, h1, h2⟩
          · exact ⟨m, Nat.lt_succ_self m, hpr, hp'⟩
      exact haux 240 le_rfl hpg240
    obtain ⟨b, hb, hbp0, hbp1⟩ := hex
    obtain ⟨g1, g88, hchk, _, _, _⟩ := GTree.checkAll_sound binTree_cert.1 b (Nat.zero_le b) (by omega)
    obtain ⟨hG, _, hc⟩ := checkBin_sound hb hchk
    have hg1 := (hG hbp0 hbp1 hp1 hx).1
    have hF_eq : TwoEnds.Ffn p s = TwoEnds.cFn p := by unfold TwoEnds.Ffn; rw [ite_eq_left hs1]
    rw [hF_eq]
    have hc_mono : TwoEnds.cFn (pGrid b) ≤ TwoEnds.cFn p := by
      unfold TwoEnds.cFn
      have hpg_pos : 0 < pGrid b := by unfold pGrid; positivity
      linarith [psi_mono hpg_pos hbp0 hp1]
    exact hg1.trans (hc.trans hc_mono)

end BinTreeCert

end EdgeCert
end Lieb

