module

public import LiebMasterReductionLean.Edges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {b : ℕ}

/-- The envelope can be checked without dividing by a diagonal product,
so the same calculation includes packets with zero columns. -/
theorem fifth_envelope_algebra {p q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hdq : d ≤ q) (hqp : q ≤ p) (hs : 11 * q ≤ 5 * p → 40 * d ≤ 29 * q) :
    (p ^ 5 + 10 * p ^ 3 * d ^ 2 + 5 * p * d ^ 4) / 16 ≤
      max (p ^ (3 / 5 : ℝ) * q ^ (2 / 5 : ℝ)) (5 * p / 8) ^ 5 := by
  have hp := hq.trans hqp
  have hq2 := pow_le_pow_left₀ hq hqp 2
  have hd2 := pow_le_pow_left₀ hd hdq 2
  have hshort (h : p ^ 4 + 10 * p ^ 2 * d ^ 2 + 5 * d ^ 4 ≤ 16 * p ^ 2 * q ^ 2) :
      (p ^ 5 + 10 * p ^ 3 * d ^ 2 + 5 * p * d ^ 4) / 16 ≤
        max (p ^ (3 / 5 : ℝ) * q ^ (2 / 5 : ℝ)) (5 * p / 8) ^ 5 := by
    refine le_trans ?_ (pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hq _)) (le_max_left _ _) 5)
    rw [mul_pow, ← Real.rpow_mul_natCast hp, ← Real.rpow_mul_natCast hq,
      show (3 / 5 : ℝ) * ↑(5 : ℕ) = ↑(3 : ℕ) by norm_num,
      show (2 / 5 : ℝ) * ↑(5 : ℕ) = ↑(2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    linarith only [mul_le_mul_of_nonneg_left h hp]
  by_cases hl : 11 * q ≤ 5 * p
  · have h29 : d ^ 2 ≤ 841 / 1600 * q ^ 2 := by
      linarith only [pow_le_pow_left₀ (by positivity) (hs hl) 2]
    by_cases hm : p ≤ 321 / 100 * q
    · apply hshort
      have h3 : p ^ 2 ≤ 103041 / 10000 * q ^ 2 := by linarith only [pow_le_pow_left₀ hp hm 2]
      have hlo := pow_le_pow_left₀ (by positivity) hl 2
      have hf := pow_le_pow_left₀ (sq_nonneg d) h29 2
      linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg p),
        mul_le_mul_of_nonneg_left h29 (sq_nonneg p),
        hf,
        mul_le_mul_of_nonneg_right hlo (sq_nonneg q), mul_nonneg (sq_nonneg p) (sq_nonneg q)]
    · refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 5*p/8)
        (le_max_right _ _) 5)
      have he : d ≤ 145 / 642 * p := by linarith [hs hl]
      have he2 := pow_le_pow_left₀ hd he 2
      have he4 := pow_le_pow_left₀ hd he 4
      linarith only [mul_le_mul_of_nonneg_left he2 (pow_nonneg hp 3),
        mul_le_mul_of_nonneg_left he4 hp, pow_nonneg hp 5]
  · apply hshort
    have h5 : p ^ 2 ≤ 5 * q ^ 2 := by
      linarith only [pow_le_pow_left₀ (by positivity) (le_of_not_ge hl) 2, sq_nonneg q]
    linarith only [mul_nonneg (sub_nonneg.mpr hq2) (sub_nonneg.mpr h5),
      mul_le_mul_of_nonneg_left hd2 (sq_nonneg p), pow_le_pow_left₀ hd hdq 4]

theorem fifth_diag_bound {A : Pack 5 b} (hA : A.PosSemidef) (i : Fin b)
    (hs : 11 * packetQ A i ≤ 5 * packetP A i →
      40 * (block A i i).det.re ≤ 29 * packetQ A i) :
    fifthDiag A i ≤ allowance A i := by
  have h := block_psd hA i
  have hd := (Complex.nonneg_iff.mp h.det_nonneg).1
  obtain ⟨hdq,hqp⟩ := packet_sandwich hA i
  have hp := packetP_nonneg hA i
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0)
    (le_trans (by positivity : 0 ≤ 5 * packetP A i / 8) (le_max_right _ _))
  rw [fifthDiag, fifth_real_pow _ (packetP A i) _ (real_cast (permanent_nonneg h)).symm
    (real_cast h.det_nonneg).symm hd (hdq.trans hqp)]
  exact fifth_envelope_algebra (packetQ_nonneg hA i) hd hdq hqp hs

/-- The numerical threshold deduced from the two shape bounds in Section 3. -/
theorem fifth_shape_threshold {p q d v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hq : 0 < q)
    (hP : p ≤ q * (1 + 10 * v^2 + 20 * v^3 + 45 * v^4 + 44 * v^5))
    (hD : d ≤ q * ((1 + 4 * v) * (1 - v)^4)) (hp : 11 * q ≤ 5 * p) :
    3 * d ≤ 2 * q := by
  have ht : 1 / 4 ≤ v := by
    by_contra! hl
    have hx : 1 + 10 * v^2 + 20 * v^3 + 45 * v^4 + 44 * v^5 < 11 / 5 := by
      linarith only [pow_le_pow_left₀ hv hl.le 2, pow_le_pow_left₀ hv hl.le 3,
        pow_le_pow_left₀ hv hl.le 4, pow_le_pow_left₀ hv hl.le 5]
    linarith [mul_lt_mul_of_pos_left hx hq]
  have hy : (1 + 4 * v) * (1 - v)^4 ≤ 2 / 3 := by
    have he : (1 + 4 * v) * (1 - v)^4 =
        81 / 128 - (v - 1 / 4) *
          (4 * v * (1-v)^3 + 2 * (v-1/4) * (1-v)^2 + 9/8 * (1-v) + 27/32) := by ring
    have hm := sub_nonneg.mpr hv1
    rw [he]
    have hz := sub_nonneg.mpr ht
    exact le_trans (sub_le_self _ (by positivity)) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hy hq.le]

end Lieb
