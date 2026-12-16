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

private lemma ref_small_norms {Xr Yr Zr Br Jr h k' s b x : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 256)
    (hX0 : 0 ≤ Xr) (hY0 : 0 ≤ Yr) (hZ0 : 0 ≤ Zr) (hB0 : 0 ≤ Br) (hJ0 : 0 ≤ Jr)
    (hXr_le : Xr ≤ 1 - s / 2) (hY_2s : Yr ≤ 2 * s ^ 2) (hZ_2s : Zr ≤ 2 * s ^ 2)
    (hBr61 : Br ≤ 61 / 100) (hJr61 : Jr ≤ 61 / 100)
    (he2 : (Balance.radius x - b) ^ 2 ≤ Balance.radius x ^ 2)
    (hrc : 1 + 12 / 10 * Balance.radius x ^ 2 ≤ exp (12 * TwoEnds.gain x / 5))
    (hh0 : 0 ≤ h) (hh1 : h ≤ (Balance.radius x - b) ^ 2)
    (hk0 : 0 ≤ k') (hk1 : k' ≤ (Balance.radius x - b) ^ 2) :
    refNorm4 (Xr + Br * h) (Yr + Br * k') (Zr + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5) ∧
    refNorm5 (Xr + Br * h) (Yr + Br * k') (Zr + Jr * k') ≤ exp (12 * TwoEnds.gain x / 5) := by
  constructor
  · have hconst : refNorm4 Xr Yr Zr ≤ 1 := by
      unfold refNorm4
      have hsq : Xr ^ 2 + Yr ^ 2 + 6 / 5 * Zr ^ 2 ≤ 1 := by
        have hxsq : Xr ^ 2 ≤ (1 - s / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hXr_le 2
        have hysq : Yr ^ 2 ≤ (2 * s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hY_2s 2
        have hzsq : Zr ^ 2 ≤ (2 * s ^ 2) ^ 2 := pow_le_pow_left₀ hZ0 hZ_2s 2
        have hs3 : s ^ 4 ≤ s / 1000 := by
          have : s ^ 2 ≤ s / 256 := by nlinarith
          have : s ^ 3 ≤ s / 256 := by nlinarith
          nlinarith
        nlinarith
      exact Real.rpow_le_one (by positivity) hsq (by norm_num)
    have hmov : refNorm4 (Br * h) (Br * k') (Jr * k') ≤ 12 / 10 * (Balance.radius x - b) ^ 2 := by
      set e2 := (Balance.radius x - b) ^ 2
      have he2_nn : 0 ≤ e2 := sq_nonneg _
      have h1 : refNorm4 (Br * h) (Br * k') (Jr * k') ≤ refNorm4 (61 / 100 * h) (61 / 100 * k') (61 / 100 * k') :=
        refNorm4_mono (by positivity) (by positivity) (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)
      have h2 : refNorm4 (61 / 100 * h) (61 / 100 * k') (61 / 100 * k') ≤ 12 / 10 * e2 := by
        have ha : (61 / 100 * h) ^ 2 + (61 / 100 * k') ^ 2 + 6 / 5 * (61 / 100 * k') ^ 2 ≤ (12 / 10 * e2) ^ 2 := by
          have hhh : h ^ 2 ≤ e2 ^ 2 := pow_le_pow_left₀ hh0 hh1 2
          have hkk : k' ^ 2 ≤ e2 ^ 2 := pow_le_pow_left₀ hk0 hk1 2
          nlinarith
        unfold refNorm4
        calc _ ≤ ((12 / 10 * e2) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) ha (by norm_num)
          _ = 12 / 10 * e2 := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      exact h1.trans h2
    have htr := refNorm4_add_le (x1 := Xr) (y1 := Yr) (z1 := Zr) (x2 := Br * h) (y2 := Br * k') (z2 := Jr * k')
      (by positivity) (by positivity) hZ0
      (by positivity) (by positivity) (by positivity)
    linarith only [htr, hconst, hmov, he2, hrc]
  · have hconst : refNorm5 Xr Yr Zr ≤ 1 := by
      unfold refNorm5
      have hsq : Xr ^ (5 / 2 : ℝ) + Yr ^ (5 / 2 : ℝ) + 2 * Zr ^ (5 / 2 : ℝ) ≤ 1 := by
        have hx5 : Xr ^ (5 / 2 : ℝ) ≤ 1 - s / 2 :=
          (Real.rpow_le_rpow_of_exponent_ge' (by positivity) (by linarith) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 5 / 2)).trans (by simpa using hXr_le)
        have hy5 : Yr ^ (5 / 2 : ℝ) ≤ 2 * s ^ 2 :=
          (Real.rpow_le_rpow_of_exponent_ge' (by positivity) (by nlinarith) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 5 / 2)).trans (by simpa using hY_2s)
        have hz5 : Zr ^ (5 / 2 : ℝ) ≤ 2 * s ^ 2 :=
          (Real.rpow_le_rpow_of_exponent_ge' hZ0 (by nlinarith) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 5 / 2)).trans (by simpa using hZ_2s)
        have hs2 : s ^ 2 ≤ s / 256 := by nlinarith
        nlinarith
      exact Real.rpow_le_one (by positivity) hsq (by norm_num)
    have hmov : refNorm5 (Br * h) (Br * k') (Jr * k') ≤ 12 / 10 * (Balance.radius x - b) ^ 2 := by
      set e2 := (Balance.radius x - b) ^ 2
      have he2_nn : 0 ≤ e2 := sq_nonneg _
      have h1 : refNorm5 (Br * h) (Br * k') (Jr * k') ≤ refNorm5 (61 / 100 * e2) (61 / 100 * e2) (61 / 100 * e2) :=
        refNorm5_mono (by positivity) (by positivity) (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)
      have h2 : refNorm5 (61 / 100 * e2) (61 / 100 * e2) (61 / 100 * e2) ≤ 12 / 10 * e2 := by
        unfold refNorm5
        have hc : (4 : ℝ) * (61 / 100 : ℝ) ^ (5 / 2 : ℝ) ≤ (12 / 10 : ℝ) ^ (5 / 2 : ℝ) := by
          have hsq : ((4 : ℝ) * (61 / 100 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 ≤ ((12 / 10 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((61 / 100 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_natCast ((12 / 10 : ℝ) ^ (5 / 2 : ℝ)) 2,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_sq_le_sq hsq (by positivity)
        have ha : (61 / 100 * e2) ^ (5 / 2 : ℝ) + (61 / 100 * e2) ^ (5 / 2 : ℝ) +
            2 * (61 / 100 * e2) ^ (5 / 2 : ℝ) ≤ (12 / 10 * e2) ^ (5 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) he2_nn, Real.mul_rpow (by norm_num) he2_nn]
          nlinarith [Real.rpow_nonneg he2_nn (5 / 2 : ℝ)]
        calc _ ≤ ((12 / 10 * e2) ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) ha (by norm_num)
          _ = 12 / 10 * e2 := by rw [← Real.rpow_mul (by positivity)]; norm_num
      exact h1.trans h2
    have htr := refNorm5_add_le (x1 := Xr) (y1 := Yr) (z1 := Zr) (x2 := Br * h) (y2 := Br * k') (z2 := Jr * k')
      (by positivity) (by positivity) hZ0
      (by positivity) (by positivity) (by positivity)
    linarith only [htr, hconst, hmov, he2, hrc]

set_option maxHeartbeats 2000000 in
/-- Analytic + tiny-box certificate for `(r13)` on `0 ≤ s ≤ 1/256`. -/
theorem r13_origin {ws : List (ℕ × ℕ × ℕ × ℕ)} (htiny : checkRefTiny ws = true)
    {s p d V b x : ℝ} (hs1 : s ≤ 1 / 256)
    (hcond : RefDiagCond s p d V b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R13Goal s p d b x := by
  have hs0 := hcond.hs0
  have hp_pos : 0 < p := by linarith [hcond.hp1]
  -- 1. Same origin estimates: 1 + 0.95*s ≤ p ≤ 1 + 1.05*s ≤ 1.01, d ≤ 1 - 0.95*s
  set t := (2 * s / 3) ^ (3 / 2 : ℝ)
  have ht_le : t ≤ 4 / 100 * s := by
    apply le_of_sq_le_sq _ (by linarith)
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have : s ^ 3 = s * s ^ 2 := by ring
    nlinarith [sq_nonneg s]
  have hp_lo : 1 + 95 / 100 * s ≤ p := by
    have : s ^ 2 / 4 ≤ s / 1024 := by nlinarith
    linarith [hcond.hp_lo3]
  have hp_hi : p ≤ 1 + 105 / 100 * s := by
    have hnn : 0 ≤ t * max 0 (3 * (if s = 0 then 0 else V / s ^ 2) - 1) / 4 :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (le_max_left _ _)) (by norm_num)
    have : s ^ 2 / 4 ≤ s / 1024 := by nlinarith
    linarith [hcond.hp_hi, hcond.hV0]
  have hp_101 : p ≤ 101 / 100 := by linarith
  have hd_hi : d ≤ 1 - 95 / 100 * s := by
    have : s ^ 2 / 4 ≤ s / 1024 := by nlinarith
    linarith [hcond.hd_hi2]
  -- X = ((p+d)/2)^2 / p^(4/5) ≤ (1 + 0.05*s)^2 / (1 + 0.95*s)^(4/5) ≤ 1 - s/2 ≤ 1!
  set fr := (p + d) / (2 * p)
  set Xr := fr ^ 2 * p ^ (6 / 5 : ℝ)
  set o := min (1 / 2) ((s + s ^ 2 / 6) / p)
  set Yr := o ^ 2 * p ^ (6 / 5 : ℝ)
  set Zr := min Yr (p ^ (1 / 5 : ℝ))
  set Br := (5 : ℝ) ^ (-8 / 25 : ℝ) * p ^ (1 / 5 : ℝ) * fr ^ (61 / 125 : ℝ)
  set Jr := (5 : ℝ) ^ (-8 / 25 : ℝ) * p ^ (-11 / 250 : ℝ)
  have hfr_nn : 0 ≤ fr := div_nonneg (by linarith [hcond.hd0]) (by linarith)
  have hfr_le1 : fr ≤ 1 := by dsimp only [fr]; rw [div_le_one (by linarith)]; linarith [hcond.hd_hi1, hcond.hp1]
  have hXr_eq : Xr = ((p + d) / 2) ^ 2 / p ^ (4 / 5 : ℝ) := by
    dsimp only [Xr, fr]
    have hpow : p ^ (6 / 5 : ℝ) / p ^ 2 = (p ^ (4 / 5 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast p 2, ← Real.rpow_sub hp_pos, ← Real.rpow_neg hp_pos.le]; norm_num
    calc ((p + d) / (2 * p)) ^ 2 * p ^ (6 / 5 : ℝ)
        = ((p + d) / 2) ^ 2 * (p ^ (6 / 5 : ℝ) / p ^ 2) := by ring
      _ = ((p + d) / 2) ^ 2 / p ^ (4 / 5 : ℝ) := by rw [hpow, ← div_eq_mul_inv]
  have hp45_ge : 1 + 74 / 100 * s ≤ p ^ (4 / 5 : ℝ) := by
    have h5 : (1 + 74 / 100 * s) ^ 5 ≤ p ^ 4 := by
      have h1 : (1 + 74 / 100 * s) ^ 5 ≤ (1 + 95 / 100 * s) ^ 4 := by
        have hs2 : s ^ 2 ≤ s / 256 := by nlinarith
        have hs3 : s ^ 3 ≤ s / 256 := by nlinarith
        have hs4 : s ^ 4 ≤ s / 256 := by nlinarith
        have hs5 : s ^ 5 ≤ s / 256 := by nlinarith
        nlinarith
      exact h1.trans (pow_le_pow_left₀ (by linarith) hp_lo 4)
    have hpow : (1 + 74 / 100 * s) ^ 5 ≤ (p ^ (4 / 5 : ℝ)) ^ 5 := by
      rw [← Real.rpow_natCast (p ^ (4 / 5 : ℝ)) 5, ← Real.rpow_mul hp_pos.le]; norm_num at h5 ⊢; exact h5
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
  have hXr_le : Xr ≤ 1 - s / 2 := by
    rw [hXr_eq, div_le_iff₀ (by positivity)]
    have h1 : (p + d) / 2 ≤ 1 + 5 / 100 * s := by linarith
    have h1_nn : 0 ≤ (p + d) / 2 := by linarith [hcond.hd0]
    have hsq : ((p + d) / 2) ^ 2 ≤ (1 + 5 / 100 * s) ^ 2 := pow_le_pow_left₀ h1_nn h1 2
    have hpoly : (1 + 5 / 100 * s) ^ 2 ≤ (1 - s / 2) * (1 + 74 / 100 * s) := by
      have : s ^ 2 ≤ s / 256 := by nlinarith
      nlinarith
    nlinarith [show 0 ≤ 1 - s / 2 by linarith]
  have hXr_le1 : Xr ≤ 1 := by linarith
  -- Split by x ≤ 1/8 (analytic with rcoerce_small!) vs 1/8 ≤ x ≤ 40 (tinySegs!) vs x ≥ 40 (ref_large_x!)
  simp only [checkRefTiny, Bool.and_eq_true, decide_eq_true_eq] at htiny
  obtain ⟨⟨hYZ0, hZ0_z, hB0_z, hJ0_z, hB12, hJ12, hY50, hZ50, ha1, ha2, ha3, ha4, ha5⟩, hws⟩ := htiny
  set tZ := U / 256
  set pZ := U
  set hZ := 101 * U / 100
  set B0Z := rpowHi (5 * U) (-8) 25
  set aZ := rpowHi hZ 6 5
  set lZ := rpowHi hZ 1 5
  set oZ := min (U / 2) (ceilDiv ((6 * U + tZ) * tZ) (6 * pZ))
  set YZ := ceilDiv (aZ * oZ * oZ) (U * U)
  set ZZ := min YZ lZ
  set BZ := up (up B0Z lZ) (rpowHi U 61 125)
  set JZ := up B0Z (rpowHi pZ (-11) 250)
  -- Prove Yr ≤ val YZ, Zr ≤ val ZZ, Br ≤ val BZ, Jr ≤ val JZ
  have htZ_eq : val tZ = 1 / 256 := by dsimp only [tZ]; unfold val; norm_num [U, Fixed.unit]
  have hhZ_eq : val hZ = 101 / 100 := by dsimp only [hZ]; unfold val; norm_num [U, Fixed.unit]
  have ha_le : p ^ (6 / 5 : ℝ) ≤ val aZ :=
    (Real.rpow_le_rpow hp_pos.le (hhZ_eq.symm ▸ hp_101) (by norm_num)).trans
      (by simpa using rpowHi_sound (by decide : 0 < hZ) (by norm_num : (0 : ℤ) < 5) ha2)
  have hl_le : p ^ (1 / 5 : ℝ) ≤ val lZ :=
    (Real.rpow_le_rpow hp_pos.le (hhZ_eq.symm ▸ hp_101) (by norm_num)).trans
      (by simpa using rpowHi_sound (by decide : 0 < hZ) (by norm_num : (0 : ℤ) < 5) ha3)
  have ho_nn : 0 ≤ o := le_min (by norm_num) (by positivity)
  have ho_le : o ≤ val oZ := by
    have h1 : (1 / 2 : ℝ) ≤ val (U / 2) := by unfold val; norm_num [U, Fixed.unit]
    have h2 : (s + s ^ 2 / 6) / p ≤ val (ceilDiv ((6 * U + tZ) * tZ) (6 * pZ)) := by
      have ha : (s + s ^ 2 / 6) / p ≤ (val tZ + val tZ ^ 2 / 6) / val pZ :=
        div_le_div₀ (by positivity) (by nlinarith [htZ_eq]) (by rw [val_U]; norm_num) (by rw [val_U]; exact hcond.hp1)
      have hb : (val tZ + val tZ ^ 2 / 6) / val pZ = val ((6 * U + tZ) * tZ) / ((6 * pZ : ℤ) : ℝ) := by
        dsimp only [pZ]; unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      exact ha.trans (hb.le.trans (le_val_ceilDiv _ (by have := u_pos_z; omega)))
    dsimp only [oZ]
    rcases le_total (U / 2) (ceilDiv ((6 * U + tZ) * tZ) (6 * pZ)) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right h]; exact (min_le_right _ _).trans h2
  have hY_le : Yr ≤ val YZ := by
    have h1 : Yr ≤ val aZ * val oZ ^ 2 := by
      have hsq := pow_le_pow_left₀ ho_nn ho_le 2
      linarith only [mul_le_mul ha_le hsq (sq_nonneg _) (Real.rpow_nonneg hp_pos.le (6 / 5 : ℝ) |>.trans ha_le)]
    have h2 : val aZ * val oZ ^ 2 = val (aZ * oZ * oZ) / ((U * U : ℤ) : ℝ) := by
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    exact h1.trans (h2.le.trans (le_val_ceilDiv _ (mul_pos Fixed.unit_z Fixed.unit_z)))
  have hZ_le : Zr ≤ val ZZ := by
    dsimp only [ZZ]
    rcases le_total YZ lZ with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hY_le
    · rw [min_eq_right h]; exact (min_le_right _ _).trans hl_le
  have hB0_le : (5 : ℝ) ^ (-8 / 25 : ℝ) ≤ val B0Z := by
    have h5 : val (5 * U) = 5 := by rw [show val (5 * U) = 5 * val U by unfold val; push_cast; ring, val_U, mul_one]
    have h := rpowHi_sound (by have := u_pos_z; omega : 0 < 5 * U) (by norm_num : (0 : ℤ) < 25) ha1
    rw [h5] at h; simpa using h
  have hB_le : Br ≤ val BZ := by
    have h12 := (mul_le_mul hB0_le hl_le (by positivity) (le_trans (by positivity) hB0_le)).trans (le_val_up _ _)
    have h3 : fr ^ (61 / 125 : ℝ) ≤ val (rpowHi U 61 125) :=
      (Real.rpow_le_rpow hfr_nn (val_U.symm ▸ hfr_le1) (by norm_num)).trans
        (by simpa using rpowHi_sound Fixed.unit_z (by norm_num : (0 : ℤ) < 125) ha4)
    exact (mul_le_mul h12 h3 (by positivity) (le_trans (by positivity) h12)).trans (le_val_up _ _)
  have hJ_le : Jr ≤ val JZ := by
    have h2 : p ^ (-11 / 250 : ℝ) ≤ val (rpowHi pZ (-11) 250) :=
      (Real.rpow_le_rpow_of_nonpos (by rw [val_U]; norm_num) (val_U.symm ▸ hcond.hp1) (by norm_num)).trans
        (by simpa using rpowHi_sound Fixed.unit_z (by norm_num : (0 : ℤ) < 250) ha5)
    exact (mul_le_mul hB0_le h2 (by positivity) (le_trans (by positivity) hB0_le)).trans (le_val_up _ _)
  rcases le_total 40 x with hx40 | hx40
  · have h12 : val (12 * U / 10) ≤ 12 / 10 := by
      have h := val_floor_div_le (12 * U) (by norm_num : (0 : ℤ) < 10)
      refine h.trans_eq ?_; unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
    have h50 : val (50 * U) = 50 := by rw [show val (50 * U) = 50 * val U by unfold val; push_cast; ring, val_U, mul_one]
    exact ref_large_x hx40 hcond.hb0 hbr (by positivity) (by positivity) (le_min (by positivity) (by positivity))
      (by positivity) (by positivity) (by linarith only [hXr_le1])
      (hY_le.trans ((Fixed.val_le.mpr hY50.le).trans_eq h50))
      (hZ_le.trans ((Fixed.val_le.mpr hZ50.le).trans_eq h50))
      (hB_le.trans ((Fixed.val_le.mpr hB12.le).trans h12))
      (hJ_le.trans ((Fixed.val_le.mpr hJ12.le).trans h12))
  rcases le_total x (1 / 8) with hx18 | hx18
  · -- x ≤ 1/8: analytic bound via rcoerce_small!
    -- N_q(X, Y, Z) ≤ 1 (since X ≤ 1 - s/2, Y, Z ≤ 2*s^2), and N_q(B*h, B*k', J*k') ≤ 1.2 * e^2!
    have hrc := rcoerce_small hx hx18
    have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
    have he2 : (Balance.radius x - b) ^ 2 ≤ Balance.radius x ^ 2 := by nlinarith only [hbr, hcond.hb0]
    have hY_2s : Yr ≤ 2 * s ^ 2 := by
      have ho_s' : o ≤ (101 / 100 : ℝ) * s := (min_le_right _ _).trans (by
        rw [div_le_iff₀ hp_pos]; have hs2 : s ^ 2 / 6 ≤ s / 100 := by nlinarith only [hs0, hs1]
        nlinarith only [hs0, hs2, hcond.hp1])
      have ho2 : o ^ 2 ≤ (101 / 100 * s) ^ 2 := pow_le_pow_left₀ ho_nn ho_s' 2
      have hp11 : p ^ (6 / 5 : ℝ) ≤ 11 / 10 := by
        calc p ^ (6 / 5 : ℝ) ≤ (101 / 100 : ℝ) ^ (2 : ℝ) :=
              (Real.rpow_le_rpow hp_pos.le hp_101 (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
          _ ≤ 11 / 10 := by norm_num
      exact (mul_le_mul ho2 hp11 (by positivity) (by positivity)).trans (by nlinarith only [sq_nonneg s])
    have hZ_2s : Zr ≤ 2 * s ^ 2 := (min_le_left _ _).trans hY_2s
    -- Bound Br, Jr ≤ 61/100 via BZ, JZ!
    have hBJ61 : BZ ≤ 61 * U / 100 ∧ JZ ≤ 61 * U / 100 := by decide +kernel
    have h61 : val (61 * U / 100) ≤ 61 / 100 := by unfold val; norm_num [U, Fixed.unit]
    have hBr61 : Br ≤ 61 / 100 := hB_le.trans ((Fixed.val_le.mpr hBJ61.1).trans h61)
    have hJr61 : Jr ≤ 61 / 100 := hJ_le.trans ((Fixed.val_le.mpr hBJ61.2).trans h61)
    have hn := @ref_small_norms Xr Yr Zr Br Jr
    constructor
    · refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0 hk1 _ => ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
      exact (@hn h k' s b x hs0 hs1 (by positivity) (by positivity) (le_min (by positivity) (by positivity))
        (by positivity) (by positivity) hXr_le hY_2s hZ_2s hBr61 hJr61 he2 hrc hh0 hh1 hk0 hk1).1
    · refine ⟨0, le_rfl, fun h k' hh0 hh1 hk0 hk1 _ => ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul, mul_zero]
      exact (@hn h k' s b x hs0 hs1 (by positivity) (by positivity) (le_min (by positivity) (by positivity))
        (by positivity) (by positivity) hXr_le hY_2s hZ_2s hBr61 hJr61 he2 hrc hh0 hh1 hk0 hk1).2
  · -- 1/8 ≤ x ≤ 40: covered by refTinySegs!
    obtain ⟨⟨j, hj1, hj2, hrj, hFj⟩, _⟩ := rTable_cover_mid hx18 hx40
    obtain ⟨j0, j1, k4, k5, hj0, hj1', hseg⟩ := checkRefSegList_cover hws hj1 hj2
    exact checkRefSeg_sound hseg hj0 hj1' hrj hFj (by positivity) (by positivity)
      (le_min (by positivity) (by positivity)) (by positivity) (by positivity) hfr_nn
      (val_U.symm ▸ hXr_le1) hY_le hZ_le hB_le hJ_le (val_U.symm ▸ hfr_le1) (Fixed.val_zero.le.trans hcond.hb0)
      Fixed.unit_z.le hYZ0 hZ0_z hB0_z hJ0_z Fixed.unit_z.le hbr

end RefSoundness

end CosetCert
end Lieb
