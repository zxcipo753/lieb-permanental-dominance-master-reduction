module

public import LiebMasterReductionLean.CosetCertData
public import LiebMasterReductionLean.EdgeGainCert
public import LiebMasterReductionLean.PacketFrame

/-!
# Coercivity of the common Gaussian gain (`rcoerce`) and precomputed radius-gain table

Builds outward-rounded `expLo`/`expHi` and `rpowLo`/`rpowHi` from `EdgeMath`, verifies the
1351-entry `rTableTree` and tilt tables against `EdgeGainData.xCellList` directly in the
kernel (`decide +kernel`), and proves:
1. `rcoerce_small`: `0 ≤ x ≤ 1/8 → 1 + 12/10 * (radius x)^2 ≤ exp (12 * gain x / 5)`
2. `rcoerce_large`: `40 ≤ x → 4 * x^2 ≤ exp (12 * gain x / 5)`
3. `rcoerce`: `0 ≤ x → 1 + 82/100 * (radius x)^2 ≤ exp (12 * gain x / 5)`
4. `rTable_cover` / `rTable_cover_mid`: covering of `[0, 40]` and `[1/8, 40]` by `rTableTree`
5. `Balance.balance_gain`: Lemma `balancing` (`(balance)`) from `PacketFrame`
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace CosetCert

open Fixed EdgeCert

private lemma u_pos_z : (0 : ℤ) < U := Fixed.unit_z
private lemma u_pos_r : (0 : ℝ) < U := Fixed.unit_pos

section ExpAndRpow

/-- Outward-rounded lower/upper bounds for `exp (val z)` for arbitrary `z : ℤ`. -/
def expLo (z : ℤ) : ℤ :=
  if z ≤ 0 then expNegLo (-z) else (U * U) / expNegHi z

def expHi (z : ℤ) : ℤ :=
  if z ≤ 0 then expNegHi (-z) else ceilDiv (U * U) (expNegLo z)

/-- Outward-rounded lower/upper bounds for `(val x) ^ (num / den)` (`x > 0, den > 0`). -/
def rpowLo (x : ℤ) (num : ℤ) (den : ℤ) : ℤ :=
  let lv := if 0 ≤ num then fastLogLo x.toNat U.toNat else fastLogHi x.toNat U.toNat
  expLo ((num * lv) / den)

def rpowHi (x : ℤ) (num : ℤ) (den : ℤ) : ℤ :=
  let lv := if 0 ≤ num then fastLogHi x.toNat U.toNat else fastLogLo x.toNat U.toNat
  expHi (ceilDiv (num * lv) den)

lemma expNegHi_pos {z : ℤ} (hz : 0 ≤ z) : 0 < expNegHi z := by
  have h := (expNeg_sound hz).2
  have hp : (0 : ℝ) < val (expNegHi z) := (Real.exp_pos _).trans_le h
  exact Fixed.val_pos.mp hp

lemma expLo_sound (z : ℤ) : val (expLo z) ≤ exp (val z) := by
  unfold expLo
  split_ifs with hle
  · have hnn : 0 ≤ -z := by omega
    have h := (expNeg_sound hnn).1
    have hneg : -val (-z) = val z := by unfold val; push_cast; ring
    rwa [hneg] at h
  · have hpos : 0 < z := by omega
    have heh_pos : 0 < expNegHi z := expNegHi_pos hpos.le
    have h1 : val ((U * U) / expNegHi z) ≤ val (U * U) / expNegHi z :=
      val_floor_div_le (U * U) heh_pos
    have h2 : val (U * U) / expNegHi z = 1 / val (expNegHi z) := by
      unfold val
      have hu : (U : ℝ) ≠ 0 := Fixed.unit_pos.ne'
      have he : (expNegHi z : ℝ) ≠ 0 := by exact_mod_cast heh_pos.ne'
      push_cast; field_simp [hu, he]
    have h3 : 1 / val (expNegHi z) ≤ 1 / exp (-val z) :=
      one_div_le_one_div_of_le (Real.exp_pos _) (expNeg_sound hpos.le).2
    have h4 : 1 / exp (-val z) = exp (val z) := by rw [Real.exp_neg, div_inv_eq_mul, one_mul]
    linarith

lemma expLo_nonneg (z : ℤ) : 0 ≤ expLo z := by
  unfold expLo
  split_ifs with hle
  · have hnn : 0 ≤ -z := by omega
    unfold expNegLo
    have h0 : 0 ≤ expNegUnitLo (ceilDiv (-z) 16) := le_max_left _ _
    have h1 : 0 ≤ dn (expNegUnitLo (ceilDiv (-z) 16)) (expNegUnitLo (ceilDiv (-z) 16)) :=
      Int.ediv_nonneg (mul_nonneg h0 h0) Fixed.unit_z.le
    have h2 : 0 ≤ dn _ _ := Int.ediv_nonneg (mul_nonneg h1 h1) Fixed.unit_z.le
    have h3 : 0 ≤ dn _ _ := Int.ediv_nonneg (mul_nonneg h2 h2) Fixed.unit_z.le
    exact Int.ediv_nonneg (mul_nonneg h3 h3) Fixed.unit_z.le
  · have hpos : 0 < z := by omega
    exact Int.ediv_nonneg (by have := u_pos_z; nlinarith) (expNegHi_pos hpos.le).le

private lemma dn_le_of_le {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ c) (hbc : b ≤ c) :
    dn a b ≤ dn c c := by
  unfold dn
  exact Int.ediv_le_ediv Fixed.unit_z (mul_le_mul hab hbc hb (ha.trans hab))

private lemma up_le_of_le {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ c) (hbc : b ≤ c) :
    up a b ≤ up c c := by
  unfold up
  have hmul : a * b ≤ c * c := mul_le_mul hab hbc hb (ha.trans hab)
  exact Int.ediv_le_ediv Fixed.unit_z (by omega)

private lemma dn_ge_of_ge {a b c : ℤ} (hc : 0 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    dn c c ≤ dn a b := by
  unfold dn
  exact Int.ediv_le_ediv Fixed.unit_z (mul_le_mul ha hb hc (hc.trans ha))

lemma expNegUnitLo_ge_of_le {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ 750000000000) :
    450000000000 ≤ expNegUnitLo t := by
  unfold expNegUnitLo
  have hUz : U = 1000000000000 := rfl
  set p2l := dn t t
  set p2h := up t t
  set p3l := dn p2l t
  set p3h := up p2h t
  set p4l := dn p3l t
  set p4h := up p3h t
  set p5l := dn p4l t
  set p5h := up p4h t
  set p6l := dn p5l t
  set p6h := up p5h t
  set p7l := dn p6l t
  set p7h := up p6h t
  set p8l := dn p7l t
  set p8h := up p7h t
  set p9h := up p8h t
  have hp2l_nn : 0 ≤ p2l := Int.ediv_nonneg (mul_nonneg ht0 ht0) Fixed.unit_z.le
  have hp3l_nn : 0 ≤ p3l := Int.ediv_nonneg (mul_nonneg hp2l_nn ht0) Fixed.unit_z.le
  have hp4l_nn : 0 ≤ p4l := Int.ediv_nonneg (mul_nonneg hp3l_nn ht0) Fixed.unit_z.le
  have hp5l_nn : 0 ≤ p5l := Int.ediv_nonneg (mul_nonneg hp4l_nn ht0) Fixed.unit_z.le
  have hp6l_nn : 0 ≤ p6l := Int.ediv_nonneg (mul_nonneg hp5l_nn ht0) Fixed.unit_z.le
  have hp7l_nn : 0 ≤ p7l := Int.ediv_nonneg (mul_nonneg hp6l_nn ht0) Fixed.unit_z.le
  have hp8l_nn : 0 ≤ p8l := Int.ediv_nonneg (mul_nonneg hp7l_nn ht0) Fixed.unit_z.le
  have hp2h_nn : 0 ≤ p2h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp3h_nn : 0 ≤ p3h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp4h_nn : 0 ≤ p4h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp5h_nn : 0 ≤ p5h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp6h_nn : 0 ≤ p6h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp7h_nn : 0 ≤ p7h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp8h_nn : 0 ≤ p8h := Int.ediv_nonneg (by nlinarith) Fixed.unit_z.le
  have hp2h_le : p2h ≤ 562500000001 := by
    dsimp only [p2h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp3h_le : p3h ≤ 421875000002 := by
    dsimp only [p3h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp4h_le : p4h ≤ 316406250003 := by
    dsimp only [p4h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp5h_le : p5h ≤ 237304687504 := by
    dsimp only [p5h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp6h_le : p6h ≤ 177978515629 := by
    dsimp only [p6h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp7h_le : p7h ≤ 133483886723 := by
    dsimp only [p7h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp8h_le : p8h ≤ 100112915044 := by
    dsimp only [p8h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hp9h_le : p9h ≤ 75084686284 := by
    dsimp only [p9h]; unfold up; rw [hUz]
    exact Int.ediv_le_of_le_mul (by norm_num) (by nlinarith)
  have hquad : 531249999999 ≤ U - t + p2l / 2 := by
    have hrem : t * t - U < p2l * U := by
      dsimp only [p2l]; unfold dn
      have hdiv := Int.mul_ediv_add_emod (t * t) U
      have hmod := Int.emod_lt_of_pos (t * t) Fixed.unit_z
      nlinarith
    have h2 : (p2l / 2) * 2 ≥ p2l - 1 := by omega
    rw [hUz] at hrem ⊢
    nlinarith
  have hc3 : ceilDiv p3h 6 ≤ 70312500001 := by unfold ceilDiv; omega
  have hc5 : ceilDiv p5h 120 ≤ 1977539063 := by unfold ceilDiv; omega
  have hc7 : ceilDiv p7h 5040 ≤ 26484899 := by unfold ceilDiv; omega
  have hc9 : ceilDiv p9h 362880 ≤ 206914 := by unfold ceilDiv; omega
  have h4 : 0 ≤ p4l / 24 := Int.ediv_nonneg hp4l_nn (by norm_num)
  have h6 : 0 ≤ p6l / 720 := Int.ediv_nonneg hp6l_nn (by norm_num)
  have h8 : 0 ≤ p8l / 40320 := Int.ediv_nonneg hp8l_nn (by norm_num)
  apply le_max_of_le_right
  change 450000000000 ≤ U - t + p2l / 2 - ceilDiv p3h 6 + p4l / 24 - ceilDiv p5h 120 +
    p6l / 720 - ceilDiv p7h 5040 + p8l / 40320 - ceilDiv p9h 362880
  omega

lemma expNegLo_pos_of_le {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z ≤ 12 * U) : 0 < expNegLo z := by
  unfold expNegLo
  have hUz : U = 1000000000000 := rfl
  have hc0 : 0 ≤ ceilDiv z 16 := by unfold ceilDiv; omega
  have hc1 : ceilDiv z 16 ≤ 750000000000 := by unfold ceilDiv; omega
  have hv0 : 450000000000 ≤ expNegUnitLo (ceilDiv z 16) := expNegUnitLo_ge_of_le hc0 hc1
  have hv1 : 202500000000 ≤ dn (expNegUnitLo (ceilDiv z 16)) (expNegUnitLo (ceilDiv z 16)) :=
    (by decide : 202500000000 ≤ dn 450000000000 450000000000).trans (dn_ge_of_ge (by norm_num) hv0 hv0)
  have hv2 : 41006250000 ≤ dn _ _ :=
    (by decide : 41006250000 ≤ dn 202500000000 202500000000).trans (dn_ge_of_ge (by norm_num) hv1 hv1)
  have hv3 : 1681512539 ≤ dn _ _ :=
    (by decide : 1681512539 ≤ dn 41006250000 41006250000).trans (dn_ge_of_ge (by norm_num) hv2 hv2)
  have hv4 : 2827484 ≤ dn _ _ :=
    (by decide : 2827484 ≤ dn 1681512539 1681512539).trans (dn_ge_of_ge (by norm_num) hv3 hv3)
  dsimp only
  omega

lemma expHi_sound {z : ℤ} (hz : z ≤ 12 * U) : exp (val z) ≤ val (expHi z) := by
  unfold expHi
  split_ifs with hle
  · have hnn : 0 ≤ -z := by omega
    have h := (expNeg_sound hnn).2
    have hneg : -val (-z) = val z := by unfold val; push_cast; ring
    rwa [hneg] at h
  · have hpos : 0 < z := by omega
    have hel_pos : 0 < expNegLo z := expNegLo_pos_of_le hpos.le hz
    have h1 : exp (val z) = 1 / exp (-val z) := by rw [Real.exp_neg, div_inv_eq_mul, one_mul]
    have h2 : 1 / exp (-val z) ≤ 1 / val (expNegLo z) :=
      one_div_le_one_div_of_le (Fixed.val_pos.mpr hel_pos) (expNeg_sound hpos.le).1
    have h3 : 1 / val (expNegLo z) = val (U * U) / expNegLo z := by
      unfold val
      have hu : (U : ℝ) ≠ 0 := Fixed.unit_pos.ne'
      have he : (expNegLo z : ℝ) ≠ 0 := by exact_mod_cast hel_pos.ne'
      push_cast; field_simp [hu, he]
    have h4 : val (U * U) / expNegLo z ≤ val (ceilDiv (U * U) (expNegLo z)) :=
      le_val_ceilDiv (U * U) hel_pos
    linarith

lemma fastLog_val_sound {x : ℤ} (hx : 0 < x) :
    val (fastLogLo x.toNat U.toNat) ≤ log (val x) ∧
    log (val x) ≤ val (fastLogHi x.toNat U.toNat) := by
  have hfl := fastLog_sound (by omega : 0 < x.toNat) (by decide : 0 < U.toNat)
  have hcast : ((x.toNat : ℝ) / (U.toNat : ℝ)) = val x := by
    have h1 : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
    have h2 : (U.toNat : ℤ) = U := by decide
    rw [← Int.cast_natCast x.toNat, h1, ← Int.cast_natCast U.toNat, h2]; rfl
  rwa [hcast] at hfl

lemma rpowLo_sound {x num den : ℤ} (hx : 0 < x) (hden : 0 < den) :
    val (rpowLo x num den) ≤ (val x) ^ ((num : ℝ) / den) := by
  have hxr : 0 < val x := Fixed.val_pos.mpr hx
  rw [Real.rpow_def_of_pos hxr]
  unfold rpowLo
  have hfl := fastLog_val_sound hx
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  split_ifs with hnum
  · have hnum_r : (0 : ℝ) ≤ num := by exact_mod_cast hnum
    have h1 : val ((num * fastLogLo x.toNat U.toNat) / den) ≤
        val (num * fastLogLo x.toNat U.toNat) / den := val_floor_div_le _ hden
    have h2 : val (num * fastLogLo x.toNat U.toNat) / den =
        ((num : ℝ) / den) * val (fastLogLo x.toNat U.toNat) := by unfold val; push_cast; ring
    have h3 : ((num : ℝ) / den) * val (fastLogLo x.toNat U.toNat) ≤
        log (val x) * ((num : ℝ) / den) := by nlinarith [hfl.1, div_nonneg hnum_r hden_r.le]
    exact (expLo_sound _).trans (Real.exp_le_exp.mpr (by linarith))
  · have hnum_r : (num : ℝ) ≤ 0 := by exact_mod_cast (show num ≤ 0 by omega)
    have h1 : val ((num * fastLogHi x.toNat U.toNat) / den) ≤
        val (num * fastLogHi x.toNat U.toNat) / den := val_floor_div_le _ hden
    have h2 : val (num * fastLogHi x.toNat U.toNat) / den =
        ((num : ℝ) / den) * val (fastLogHi x.toNat U.toNat) := by unfold val; push_cast; ring
    have h3 : ((num : ℝ) / den) * val (fastLogHi x.toNat U.toNat) ≤
        log (val x) * ((num : ℝ) / den) := by nlinarith [hfl.2, div_nonpos_of_nonpos_of_nonneg hnum_r hden_r.le]
    exact (expLo_sound _).trans (Real.exp_le_exp.mpr (by linarith))

lemma rpowHi_sound {x num den : ℤ} (hx : 0 < x) (hden : 0 < den)
    (hle : ceilDiv (num * (if 0 ≤ num then fastLogHi x.toNat U.toNat else fastLogLo x.toNat U.toNat)) den ≤ 12 * U) :
    (val x) ^ ((num : ℝ) / den) ≤ val (rpowHi x num den) := by
  have hxr : 0 < val x := Fixed.val_pos.mpr hx
  rw [Real.rpow_def_of_pos hxr]
  unfold rpowHi
  have hfl := fastLog_val_sound hx
  have hden_r : (0 : ℝ) < den := by exact_mod_cast hden
  split_ifs with hnum
  · rw [ite_eq_left hnum] at hle
    have hnum_r : (0 : ℝ) ≤ num := by exact_mod_cast hnum
    have h1 : val (num * fastLogHi x.toNat U.toNat) / den ≤
        val (ceilDiv (num * fastLogHi x.toNat U.toNat) den) := le_val_ceilDiv _ hden
    have h2 : val (num * fastLogHi x.toNat U.toNat) / den =
        ((num : ℝ) / den) * val (fastLogHi x.toNat U.toNat) := by unfold val; push_cast; ring
    have h3 : log (val x) * ((num : ℝ) / den) ≤
        ((num : ℝ) / den) * val (fastLogHi x.toNat U.toNat) := by nlinarith [hfl.2, div_nonneg hnum_r hden_r.le]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expHi_sound hle)
  · rw [ite_eq_right hnum] at hle
    have hnum_r : (num : ℝ) ≤ 0 := by exact_mod_cast (show num ≤ 0 by omega)
    have h1 : val (num * fastLogLo x.toNat U.toNat) / den ≤
        val (ceilDiv (num * fastLogLo x.toNat U.toNat) den) := le_val_ceilDiv _ hden
    have h2 : val (num * fastLogLo x.toNat U.toNat) / den =
        ((num : ℝ) / den) * val (fastLogLo x.toNat U.toNat) := by unfold val; push_cast; ring
    have h3 : log (val x) * ((num : ℝ) / den) ≤
        ((num : ℝ) / den) * val (fastLogLo x.toNat U.toNat) := by nlinarith [hfl.1, div_nonpos_of_nonpos_of_nonneg hnum_r hden_r.le]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expHi_sound hle)

end ExpAndRpow

section RTableCert

/-- Check a single subinterval `j ∈ {0, 1, 2}` of `XCell c` against `rTableTree.get idx`
and check `(rcoerce)` simultaneously. -/
def checkRSub (c : XCell) (g0 gp : ℤ) (j : ℤ) (idx : ℕ) : Bool :=
  let a := c.x0 + (c.x1 - c.x0) * j / 3
  let b := c.x0 + (c.x1 - c.x0) * (j + 1) / 3
  let ga := g0 + dn gp (a - c.x0)
  let rb := ceilDiv (b * b) (U + b)
  let F := expLo ((12 * ga) / 5)
  let entry := rTableTree.get idx
  let prev := rTableTree.get (idx - 1)
  decide (entry.1 = rb ∧ entry.2 = F ∧
    prev.1 ≤ entry.1 ∧ prev.2 ≤ entry.2 ∧
    fastLogHi (100 * U * U + 82 * rb * rb).toNat (100 * U * U).toNat ≤ (12 * ga) / 5)

def checkRTableList (idx : ℕ) : List XCell → Bool
  | [] => decide (idx = 1351)
  | c :: rest =>
      let g0 := gainLo c.x0 c.zIdx
      let gp := gpLo c.x0 c.x1
      checkRSub c g0 gp 0 idx &&
      checkRSub c g0 gp 1 (idx + 1) &&
      checkRSub c g0 gp 2 (idx + 2) &&
      checkRTableList (idx + 3) rest

def checkRTable : Bool :=
  decide (rTableTree.get 0 = (ceilDiv U 72, U)) &&
  checkRTableList 1 xCellList

def checkTilt100 : ℕ → Bool
  | 0 => decide (tilt100Tree.get 0 = expNegHi 0)
  | k + 1 => decide (tilt100Tree.get (k + 1) = expNegHi (((k + 1 : ℕ) : ℤ) * U / 10)) && checkTilt100 k

def checkTiltRef : ℕ → Bool
  | 0 => decide (tiltRefTree.get 0 = (expNegHi 0, expNegHi 0, expNegHi 0))
  | k + 1 =>
      let kz : ℤ := (k + 1 : ℕ)
      decide (tiltRefTree.get (k + 1) = (expNegHi (kz * U / 10), expNegHi (kz * 3 * U / 50), expNegHi (kz * 2 * U / 25))) &&
      checkTiltRef k

theorem rTable_cert : checkRTable = true := by decide +kernel
theorem tilt100_cert : checkTilt100 100 = true := by decide +kernel
theorem tiltRef_cert : checkTiltRef 80 = true := by decide +kernel

lemma tilt100_sound {k : ℕ} (hk : k ≤ 100) :
    exp (-((k : ℝ) / 10)) ≤ val (tilt100Tree.get k) := by
  have aux : ∀ n, checkTilt100 n = true → ∀ k ≤ n, tilt100Tree.get k = expNegHi ((k : ℤ) * U / 10) := by
    intro n
    induction n with
    | zero =>
      intro h k hk0
      have : k = 0 := by omega
      subst this
      simpa [checkTilt100] using h
    | succ m ih =>
      intro h k hkm
      simp only [checkTilt100, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · exact ih h.2 k (Nat.lt_succ_iff.mp hlt)
      · exact h.1
  have heq := aux 100 tilt100_cert k hk
  rw [heq]
  have harg : val ((k : ℤ) * U / 10) ≤ (k : ℝ) / 10 := by
    have h1 := val_floor_div_le ((k : ℤ) * U) (by norm_num : (0 : ℤ) < 10)
    refine h1.trans_eq ?_
    unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
  have hnn : 0 ≤ (k : ℤ) * U / 10 := Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg k) Fixed.unit_z.le) (by norm_num)
  exact (Real.exp_le_exp.mpr (by linarith)).trans (expNeg_sound hnn).2

lemma tiltRef_sound {k : ℕ} (hk : k ≤ 80) :
    exp (-((k : ℝ) / 10)) ≤ val (tiltRefTree.get k).1 ∧
    exp (-((k : ℝ) * 3 / 50)) ≤ val (tiltRefTree.get k).2.1 ∧
    exp (-((k : ℝ) * 2 / 25)) ≤ val (tiltRefTree.get k).2.2 := by
  have aux : ∀ n, checkTiltRef n = true → ∀ k ≤ n,
      tiltRefTree.get k = (expNegHi ((k : ℤ) * U / 10), expNegHi ((k : ℤ) * 3 * U / 50), expNegHi ((k : ℤ) * 2 * U / 25)) := by
    intro n
    induction n with
    | zero =>
      intro h k hk0
      have : k = 0 := by omega
      subst this
      simpa [checkTiltRef] using h
    | succ m ih =>
      intro h k hkm
      simp only [checkTiltRef, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · exact ih h.2 k (Nat.lt_succ_iff.mp hlt)
      · exact h.1
  have heq := aux 80 tiltRef_cert k hk
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · have harg : val ((k : ℤ) * U / 10) ≤ (k : ℝ) / 10 :=
      (val_floor_div_le _ (by norm_num : (0 : ℤ) < 10)).trans_eq (by unfold val; push_cast; field_simp [Fixed.unit_pos.ne'])
    have hnn : 0 ≤ (k : ℤ) * U / 10 := Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg k) Fixed.unit_z.le) (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expNeg_sound hnn).2
  · have harg : val ((k : ℤ) * 3 * U / 50) ≤ (k : ℝ) * 3 / 50 :=
      (val_floor_div_le _ (by norm_num : (0 : ℤ) < 50)).trans_eq (by unfold val; push_cast; field_simp [Fixed.unit_pos.ne'])
    have hnn : 0 ≤ (k : ℤ) * 3 * U / 50 := Int.ediv_nonneg (by have := u_pos_z; positivity) (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expNeg_sound hnn).2
  · have harg : val ((k : ℤ) * 2 * U / 25) ≤ (k : ℝ) * 2 / 25 :=
      (val_floor_div_le _ (by norm_num : (0 : ℤ) < 25)).trans_eq (by unfold val; push_cast; field_simp [Fixed.unit_pos.ne'])
    have hnn : 0 ≤ (k : ℤ) * 2 * U / 25 := Int.ediv_nonneg (by have := u_pos_z; positivity) (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expNeg_sound hnn).2

lemma rTable_step_mono : ∀ {j : ℕ}, 1 ≤ j → j ≤ 1350 →
    (rTableTree.get (j - 1)).1 ≤ (rTableTree.get j).1 ∧
    (rTableTree.get (j - 1)).2 ≤ (rTableTree.get j).2 := by
  have hcert := rTable_cert
  simp only [checkRTable, Bool.and_eq_true, decide_eq_true_eq] at hcert
  have aux : ∀ (idx : ℕ) (L : List XCell), checkRTableList idx L = true →
      ∀ j, idx ≤ j → j < idx + 3 * L.length →
      (rTableTree.get (j - 1)).1 ≤ (rTableTree.get j).1 ∧
      (rTableTree.get (j - 1)).2 ≤ (rTableTree.get j).2 := by
    intro idx L
    induction L generalizing idx with
    | nil => intro _ j hj1 hj2; simp at hj2; omega
    | cons c rest ih =>
      intro h j hj1 hj2
      simp only [checkRTableList, Bool.and_eq_true] at h
      simp only [List.length_cons] at hj2
      rcases (by omega : j = idx ∨ j = idx + 1 ∨ j = idx + 2 ∨ idx + 3 ≤ j) with rfl | rfl | rfl | hge
      · have h0 := h.1.1.1; simp only [checkRSub, decide_eq_true_eq] at h0; exact ⟨h0.2.2.1, h0.2.2.2.1⟩
      · have h1 := h.1.1.2; simp only [checkRSub, decide_eq_true_eq] at h1; exact ⟨h1.2.2.1, h1.2.2.2.1⟩
      · have h2 := h.1.2; simp only [checkRSub, decide_eq_true_eq] at h2; exact ⟨h2.2.2.1, h2.2.2.2.1⟩
      · exact ih (idx + 3) h.2 j hge (by omega)
  have hlen : 1 + 3 * xCellList.length = 1351 := by
    have auxL : ∀ (k : ℕ) (M : List XCell), checkRTableList k M = true → k + 3 * M.length = 1351 := by
      intro k M
      induction M generalizing k with
      | nil => intro h; simp only [checkRTableList, decide_eq_true_eq] at h; simp [h]
      | cons d ds ihM =>
        intro h; simp only [checkRTableList, Bool.and_eq_true] at h
        have := ihM (k + 3) h.2; simp at this ⊢; omega
    exact auxL 1 xCellList hcert.2
  intro j hj1 hj2
  exact aux 1 xCellList hcert.2 j hj1 (by omega)

lemma rTable_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 1350) :
    (rTableTree.get i).1 ≤ (rTableTree.get j).1 ∧
    (rTableTree.get i).2 ≤ (rTableTree.get j).2 := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hij with hlt | rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt) (by omega)
      have h2 := rTable_step_mono (j := m + 1) (by omega) hj
      simp only [Nat.add_sub_cancel] at h2
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · exact ⟨le_rfl, le_rfl⟩

lemma radius_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Balance.radius x ≤ Balance.radius y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold Balance.radius
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hfac : 0 ≤ (y - x) * (y + x + x * y) := mul_nonneg (by linarith) (by positivity)
  nlinarith

lemma rTable_cover_mid {x : ℝ} (hlo : 1 / 8 ≤ x) (hhi : x ≤ 40) :
    (∃ j, 1 ≤ j ∧ j ≤ 1350 ∧
      Balance.radius x ≤ val (rTableTree.get j).1 ∧
      val (rTableTree.get j).2 ≤ exp (12 * TwoEnds.gain x / 5)) ∧
    1 + 82 / 100 * Balance.radius x ^ 2 ≤ exp (12 * TwoEnds.gain x / 5) := by
  have hcert := rTable_cert
  simp only [checkRTable, Bool.and_eq_true, decide_eq_true_eq] at hcert
  have h18 : val (U / 8) = 1 / 8 := by unfold val; norm_num [U, Fixed.unit]
  have hfind1 : ∃ c g0 gp jSub idxSub, 1 ≤ idxSub ∧ idxSub ≤ 1350 ∧
      checkXCell c = true ∧ checkRSub c g0 gp jSub idxSub = true ∧
      g0 = gainLo c.x0 c.zIdx ∧ gp = gpLo c.x0 c.x1 ∧
      (0 ≤ jSub ∧ jSub ≤ 2) ∧
      val (c.x0 + (c.x1 - c.x0) * jSub / 3) ≤ x ∧
      x ≤ val (c.x0 + (c.x1 - c.x0) * (jSub + 1) / 3) := by
    have aux : ∀ (idx : ℕ) (cur : ℤ) (L : List XCell), 1 ≤ idx → idx < 1351 →
        checkXCellsFrom cur L = true → checkRTableList idx L = true →
        val cur ≤ x → x ≤ 40 →
        ∃ c g0 gp jSub idxSub, 1 ≤ idxSub ∧ idxSub ≤ 1350 ∧
          checkXCell c = true ∧ checkRSub c g0 gp jSub idxSub = true ∧
          g0 = gainLo c.x0 c.zIdx ∧ gp = gpLo c.x0 c.x1 ∧
          (0 ≤ jSub ∧ jSub ≤ 2) ∧
          val (c.x0 + (c.x1 - c.x0) * jSub / 3) ≤ x ∧
          x ≤ val (c.x0 + (c.x1 - c.x0) * (jSub + 1) / 3) := by
      intro idx cur L
      induction L generalizing idx cur with
      | nil =>
        intro hidx hidx_lt _ hrt _ _
        simp only [checkRTableList, decide_eq_true_eq] at hrt
        omega
      | cons c rest ih =>
        intro hidx _ hx hrt hlo' hhi'
        rw [checkXCellsFrom] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
        simp only [checkRTableList, Bool.and_eq_true] at hrt
        have hlen_rest : idx + 3 + 3 * rest.length = 1351 := by
          have auxL : ∀ (k : ℕ) (M : List XCell), checkRTableList k M = true → k + 3 * M.length = 1351 := by
            intro k M
            induction M generalizing k with
            | nil => intro h; simp only [checkRTableList, decide_eq_true_eq] at h; simp [h]
            | cons d ds ihM =>
              intro h; simp only [checkRTableList, Bool.and_eq_true] at h
              have := ihM (k + 3) h.2; simp at this ⊢; omega
          exact auxL (idx + 3) rest hrt.2
        have hchk := hx.1.2
        simp only [checkXCell, Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨⟨⟨_, h01, _, _, _⟩, _⟩, _⟩, _⟩, _⟩ := hchk
        rcases le_total x (val c.x1) with hxle | hxge
        · have hc0 : val c.x0 ≤ x := hx.1.1 ▸ hlo'
          set a1 := c.x0 + (c.x1 - c.x0) * 1 / 3
          set a2 := c.x0 + (c.x1 - c.x0) * 2 / 3
          have ha0 : c.x0 + (c.x1 - c.x0) * 0 / 3 = c.x0 := by ring_nf; omega
          have ha3 : c.x0 + (c.x1 - c.x0) * 3 / 3 = c.x1 := by
            rw [Int.mul_ediv_cancel _ (by norm_num : (3 : ℤ) ≠ 0)]; omega
          by_cases h1 : x ≤ val a1
          · exact ⟨c, gainLo c.x0 c.zIdx, gpLo c.x0 c.x1, 0, idx,
              by omega, by omega, hx.1.2, hrt.1.1.1, rfl, rfl, ⟨by omega, by omega⟩,
              by rw [ha0]; exact hc0, h1⟩
          · by_cases h2 : x ≤ val a2
            · exact ⟨c, gainLo c.x0 c.zIdx, gpLo c.x0 c.x1, 1, idx + 1,
                by omega, by omega, hx.1.2, hrt.1.1.2, rfl, rfl, ⟨by omega, by omega⟩,
                le_of_not_ge h1, h2⟩
            · exact ⟨c, gainLo c.x0 c.zIdx, gpLo c.x0 c.x1, 2, idx + 2,
                by omega, by omega, hx.1.2, hrt.1.2, rfl, rfl, ⟨by omega, by omega⟩,
                le_of_not_ge h2, by rw [show (2 : ℤ) + 1 = 3 by rfl, ha3]; exact hxle⟩
        · cases rest with
          | nil =>
            simp only [checkXCellsFrom, decide_eq_true_eq, beq_iff_eq] at hx
            have h40 : val c.x1 = 40 := by rw [hx.2]; unfold val; norm_num [U, Fixed.unit]
            have hxeq : x = val c.x1 := le_antisymm (h40.symm ▸ hhi') hxge
            have ha2_le : val (c.x0 + (c.x1 - c.x0) * 2 / 3) ≤ val c.x1 := Fixed.val_le.mpr (by omega)
            have ha3 : c.x0 + (c.x1 - c.x0) * 3 / 3 = c.x1 := by
              rw [Int.mul_ediv_cancel _ (by norm_num : (3 : ℤ) ≠ 0)]; omega
            exact ⟨c, gainLo c.x0 c.zIdx, gpLo c.x0 c.x1, 2, idx + 2,
              by omega, by omega, hx.1.2, hrt.1.2, rfl, rfl, ⟨by omega, by omega⟩,
              hxeq.symm ▸ ha2_le, by rw [show (2 : ℤ) + 1 = 3 by rfl, ha3]; exact hxeq.le⟩
          | cons d ds =>
            simp only [List.length_cons] at hlen_rest
            exact ih (idx + 3) c.x1 (by omega) (by omega) hx.2 hrt.2 hxge hhi'
    exact aux 1 (U / 8) xCellList le_rfl (by omega) xCells_cert hcert.2 (h18.symm ▸ hlo) hhi
  obtain ⟨c, g0, gp, jSub, idxSub, hidx1, hidx2, hchk, hsub, rfl, rfl, ⟨hj0, hj2⟩, hxa, hxb⟩ := hfind1
  simp only [checkXCell, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hx0_pos, hx01, hgp_pos, hzg, _⟩, _⟩, _⟩, _⟩, _⟩ := hchk
  simp only [checkRSub, decide_eq_true_eq] at hsub
  obtain ⟨hrEq, hFEq, _, _, hrco⟩ := hsub
  set a := c.x0 + (c.x1 - c.x0) * jSub / 3
  set b := c.x0 + (c.x1 - c.x0) * (jSub + 1) / 3
  set ga := gainLo c.x0 c.zIdx + dn (gpLo c.x0 c.x1) (a - c.x0)
  set rb := ceilDiv (b * b) (U + b)
  have ha_ge : c.x0 ≤ a := by dsimp only [a]; nlinarith [Int.ediv_nonneg (mul_nonneg (show 0 ≤ c.x1 - c.x0 by omega) hj0) (by norm_num : (0 : ℤ) ≤ 3)]
  have hb_le : b ≤ c.x1 := by
    dsimp only [b]
    have hmul : (c.x1 - c.x0) * (jSub + 1) ≤ (c.x1 - c.x0) * 3 := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hdiv : (c.x1 - c.x0) * (jSub + 1) / 3 ≤ c.x1 - c.x0 := by
      refine (Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 3) hmul).trans_eq ?_
      exact Int.mul_ediv_cancel _ (by norm_num)
    omega
  have hb_pos : 0 < b := by
    have ha_le_b : a ≤ b := by
      dsimp only [a, b]
      have hmul : (c.x1 - c.x0) * jSub ≤ (c.x1 - c.x0) * (jSub + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 3) hmul
      omega
    omega
  have hx_ge_c0 : val c.x0 ≤ x := (Fixed.val_le.mpr ha_ge).trans hxa
  have hx_le_c1 : x ≤ val c.x1 := hxb.trans (Fixed.val_le.mpr hb_le)
  have hrad_le : Balance.radius x ≤ val rb :=
    (radius_mono (by linarith) hxb).trans (radius_int_bounds hb_pos).2
  have hgain_x0 : val (gainLo c.x0 c.zIdx) ≤ TwoEnds.gain (val c.x0) :=
    gainLo_sound hx0_pos (fun hgt => hzg.resolve_left (by omega))
  have hgain_lin := gpLo_sound hx0_pos hx01.le hx_ge_c0 hx_le_c1
  have hga_le : val ga ≤ TwoEnds.gain x := by
    have h1 : val ga = val (gainLo c.x0 c.zIdx) + val (dn (gpLo c.x0 c.x1) (a - c.x0)) := by
      dsimp only [ga]; unfold val; push_cast; ring
    have h2 : val (dn (gpLo c.x0 c.x1) (a - c.x0)) ≤ val (gpLo c.x0 c.x1) * val (a - c.x0) :=
      val_dn_le _ _
    have h3 : val (a - c.x0) = val a - val c.x0 := by unfold val; push_cast; ring
    have hgp_nn : 0 ≤ val (gpLo c.x0 c.x1) := Fixed.val_nonneg.mpr hgp_pos.le
    nlinarith
  have h12_5 : val ((12 * ga) / 5) ≤ 12 * TwoEnds.gain x / 5 := by
    have h1 : val ((12 * ga) / 5) ≤ val (12 * ga) / (5 : ℤ) := val_floor_div_le (12 * ga) (by norm_num)
    have h2 : val (12 * ga) / ((5 : ℤ) : ℝ) = 12 * val ga / 5 := by unfold val; push_cast; ring
    linarith
  have hF_le : val (expLo ((12 * ga) / 5)) ≤ exp (12 * TwoEnds.gain x / 5) :=
    (expLo_sound _).trans (Real.exp_le_exp.mpr h12_5)
  constructor
  · exact ⟨idxSub, hidx1, hidx2, hrEq.symm ▸ hrad_le, hFEq.symm ▸ hF_le⟩
  · -- Prove rcoerce from hrco!
    have hrb_nn : 0 ≤ rb := by
      dsimp only [rb]; unfold ceilDiv; have := u_pos_z
      exact Int.ediv_nonneg (by nlinarith) (by omega)
    have hnum_pos : 0 < 100 * U * U + 82 * rb * rb := by have := u_pos_z; nlinarith
    have hfl := (fastLog_sound (by omega : 0 < (100 * U * U + 82 * rb * rb).toNat)
      (by decide : 0 < (100 * U * U).toNat)).2
    have hcast : (((100 * U * U + 82 * rb * rb).toNat : ℝ) / ((100 * U * U).toNat : ℝ)) =
        1 + 82 / 100 * val rb ^ 2 := by
      have h1 : ((100 * U * U + 82 * rb * rb).toNat : ℤ) = 100 * U * U + 82 * rb * rb :=
        Int.toNat_of_nonneg hnum_pos.le
      have h2 : ((100 * U * U).toNat : ℤ) = 100 * U * U := by decide
      rw [← Int.cast_natCast _ , h1, ← Int.cast_natCast _, h2]
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    rw [hcast] at hfl
    have hrad_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
    have hlog_le : log (1 + 82 / 100 * Balance.radius x ^ 2) ≤ 12 * TwoEnds.gain x / 5 := by
      have h1 : log (1 + 82 / 100 * Balance.radius x ^ 2) ≤ log (1 + 82 / 100 * val rb ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have h2 : val (fastLogHi (100 * U * U + 82 * rb * rb).toNat (100 * U * U).toNat) ≤ val ((12 * ga) / 5) :=
        Fixed.val_le.mpr hrco
      linarith
    have := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by positivity)] at this

lemma rcoerce_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    1 + 12 / 10 * Balance.radius x ^ 2 ≤ exp (12 * TwoEnds.gain x / 5) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [Balance.radius, TwoEnds.gain, Panels.phi_zero, Panels.cost]
  · set r := Balance.radius x
    have hr_pos : 0 < r := by dsimp only [r]; unfold Balance.radius; positivity
    have hr_le : r ≤ 1 / 72 := (gain_small_x hx_pos hx1).2.2
    have hphi := Panels.phi_small hx_pos.le
    have hgap := Panels.log_gap hx_pos.le
    have hdiff : Panels.floorSmall x - Panels.cost x = r * (x - log (1 + x)) / (1 + r) - x ^ 5 / 4 := by
      unfold Panels.floorSmall Panels.cost
      change x - log (1 + x) - x ^ 5 / 4 - (x - log (1 + x)) / (1 + r) = _
      field_simp [(by positivity : 1 + r ≠ 0)]; ring
    have hx5 : x ^ 5 ≤ 81 / 512 * r ^ 2 := by
      have he : x ^ 5 = x * (1 + x) ^ 2 * r ^ 2 := by
        dsimp only [r]; unfold Balance.radius; field_simp [(by positivity : 1 + x ≠ 0)]
      rw [he]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r)
    have hterm1 : 36 / 73 * r ^ 2 ≤ r * (x - log (1 + x)) / (1 + r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hgap hr_pos.le, sq_nonneg r]
    have hgain : 1 / 2 * r ^ 2 ≤ TwoEnds.gain x := by
      unfold TwoEnds.gain; nlinarith [hphi, hdiff, hx5, hterm1, sq_nonneg r]
    have hexp := Real.add_one_le_exp (12 * TwoEnds.gain x / 5)
    linarith

lemma rcoerce_large {x : ℝ} (hx : 40 ≤ x) :
    4 * x ^ 2 ≤ exp (12 * TwoEnds.gain x / 5) := by
  have hx0 : 0 < x := by linarith
  have hg := gain_large_x hx
  -- Need log(4 * x^2) ≤ 24/5 * (log x - 1578/1000), i.e., log 4 + 24/5 * 1578/1000 ≤ 14/5 * log x
  have hlog40_le : log 40 ≤ log x := Real.log_le_log (by norm_num) hx
  have hfl40 := (fastLog_sound (by decide : 0 < 40) (by decide : 0 < 1)).1
  have hfl4 := (fastLog_sound (by decide : 0 < 4) (by decide : 0 < 1)).2
  norm_num at hfl40 hfl4
  have hnum : (val (fastLogHi 4 1)) + 24 / 5 * (1578 / 1000 : ℝ) ≤ 14 / 5 * val (fastLogLo 40 1) := by
    have hc : 10000 * fastLogHi 4 1 + 75744 * U ≤ 28000 * fastLogLo 40 1 := by decide +kernel
    have hcr : ((10000 * fastLogHi 4 1 + 75744 * U : ℤ) : ℝ) ≤ ((28000 * fastLogLo 40 1 : ℤ) : ℝ) := by
      exact_mod_cast hc
    push_cast at hcr
    unfold val
    have hu := Fixed.unit_pos
    have hdiv : (10000 * (fastLogHi 4 1 : ℝ) + 75744 * U) / (10000 * U) ≤
        (28000 * (fastLogLo 40 1 : ℝ)) / (10000 * U) := div_le_div_of_nonneg_right hcr (by positivity)
    field_simp [hu.ne'] at hdiv ⊢
    linarith
  have hlog_ineq : log (4 * x ^ 2) ≤ 12 * TwoEnds.gain x / 5 := by
    rw [Real.log_mul (by norm_num) (pow_pos hx0 2).ne', Real.log_pow]
    push_cast
    linarith
  have := Real.exp_le_exp.mpr hlog_ineq
  rwa [Real.exp_log (by positivity)] at this

/-- Equation `(rcoerce)`: `1 + 0.82 * r^2 ≤ exp (12 * g(r) / 5)` for ALL `x ≥ 0`. -/
theorem rcoerce {x : ℝ} (hx : 0 ≤ x) :
    1 + 82 / 100 * Balance.radius x ^ 2 ≤ exp (12 * TwoEnds.gain x / 5) := by
  rcases le_total x (1 / 8) with h18 | h18
  · linarith [rcoerce_small hx h18, sq_nonneg (Balance.radius x)]
  · rcases le_total x 40 with h40 | h40
    · exact (rTable_cover_mid h18 h40).2
    · have hrad : Balance.radius x ≤ x := by
        unfold Balance.radius; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hrad_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
      have hsq : Balance.radius x ^ 2 ≤ x ^ 2 := by nlinarith
      nlinarith [rcoerce_large h40]

lemma rTable_cover {x : ℝ} (hx0 : 0 ≤ x) (hx40 : x ≤ 40) :
    ∃ j ≤ 1350, Balance.radius x ≤ val (rTableTree.get j).1 ∧
      val (rTableTree.get j).2 ≤ exp (12 * TwoEnds.gain x / 5) := by
  rcases le_total x (1 / 8) with h18 | h18
  · have hcert := rTable_cert
    simp only [checkRTable, Bool.and_eq_true, decide_eq_true_eq] at hcert
    refine ⟨0, by omega, ?_, ?_⟩
    · rw [hcert.1]; dsimp only
      have hr : Balance.radius x ≤ 1 / 72 := by
        rcases hx0.eq_or_lt with rfl | hpos
        · norm_num [Balance.radius]
        · exact (gain_small_x hpos h18).2.2
      have hceil : (1 : ℝ) / 72 ≤ val (ceilDiv U 72) := by
        have h := le_val_ceilDiv U (by norm_num : (0 : ℤ) < 72)
        rw [val_U] at h; simpa using h
      exact hr.trans hceil
    · rw [hcert.1]; dsimp only; rw [val_U]
      have hg := rcoerce_small hx0 h18
      nlinarith [sq_nonneg (Balance.radius x)]
  · obtain ⟨⟨j, _, hj2, hr, hF⟩, _⟩ := rTable_cover_mid h18 hx40
    exact ⟨j, hj2, hr, hF⟩

end RTableCert

end CosetCert

namespace Balance

/-- Lemma `balancing` (`(balance)`): exact Gaussian balancing gain inequality for arbitrary packet size `a`. -/
theorem balance_gain {a b : ℕ} [NeZero a] {A : Pack a b} (hA : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {B : Fin b → ℝ} {H : Matrix (Fin b) (Fin b) ℝ}
    (hb : ∀ i, 0 ≤ B i) (hh : ∀ i j, 0 ≤ H i j) (hs : H.IsSymm)
    (hf : ∀ i j, frame B H i j ^ a ≤ ∏ k, rowEnergy (block A i j) k) :
    ∃ x u : Fin b → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 < u i) ∧
      (∀ i, radius (x i) = B i + ∑ j, H i j * (u j / u i)) ∧
      (∑ i, (a : ℝ) * TwoEnds.gain (x i)) ≤ 2 * Real.log A.permanent.re := by
  obtain ⟨x, u, hx, hp, he, hr, _⟩ := scales_exist hb hh hs
  have hc := covariance_of_tilt gaussian_tilt _ A hA hu (fun r => coefficient (x r.1))
    (fun r => coefficient_nonneg (hx r.1))
  rw [Fintype.sum_prod_type] at hc
  simp only [variance_increment] at hc
  refine ⟨x, u, hx, hp, hr, ?_⟩
  have hsum : ∑ i, (a : ℝ) * (Panels.phi (x i) - Panels.cost (x i)) ≤ Real.log A.permanent.re := by
    refine le_trans ?_ hc
    apply Finset.sum_le_sum
    intro i _
    exact Panels.packet_average (hx i) (variance_lower hu hx i) (frame_product hx hb hh he hf i)
  have heq : ∑ i, (a : ℝ) * TwoEnds.gain (x i) =
      2 * ∑ i, (a : ℝ) * (Panels.phi (x i) - Panels.cost (x i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold TwoEnds.gain; ring
  linarith

end Balance

end Lieb
