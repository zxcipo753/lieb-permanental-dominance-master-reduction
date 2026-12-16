module

public import LiebMasterReductionLean.Normalize
public import LiebMasterReductionLean.FifthFinish

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ} {A B : Pack a b} {w : Fin b × Fin a → ℝ}

def packetWeight (w : Fin b × Fin a → ℝ) (i : Fin b) := ∏ k, w (i,k)

theorem packetWeight_nonneg (hw : ∀ i, 0 ≤ w i) (i : Fin b) :
    0 ≤ packetWeight w i := Finset.prod_nonneg fun _ _ => hw _

theorem packet_per_scale (h : Rescaling A B w) (i j : Fin b) :
    (block A i j).permanent =
      ((packetWeight w i * packetWeight w j : ℝ) : ℂ) * (block B i j).permanent := by
  simp only [packetWeight, Complex.ofReal_mul, Complex.ofReal_prod]
  exact scaled_perm _ _ (fun k l => h (i,k) (j,l))

theorem packet_det_scale (h : Rescaling A B w) (i j : Fin b) :
    (block A i j).det =
      ((packetWeight w i * packetWeight w j : ℝ) : ℂ) * (block B i j).det := by
  rw [← det_line, ← det_line]
  exact normalized_line _ (fun k => w (i,k)) (fun l => w (j,l)) (fun k l => h (i,k) (j,l))

theorem packetP_scale (h : Rescaling A B w) (i : Fin b) :
    packetP A i = packetWeight w i ^ 2 * packetP B i := by
  rw [packetP,packetP,packet_per_scale h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul, sub_zero, sq]

theorem packetQ_scale (h : Rescaling A B w) (i : Fin b) :
    packetQ A i = packetWeight w i ^ 2 * packetQ B i := by
  rw [packetQ,packetQ,packetWeight,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  change (A (i,k) (i,k)).re = _ * (B (i,k) (i,k)).re
  rw [h]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem price_scale (h : Rescaling A B w) (hw : ∀ i, 0 ≤ w i) (i j : Fin b) :
    maxPD (block A i j) = packetWeight w i * maxPD (block B i j) * packetWeight w j := by
  have hn := mul_nonneg (packetWeight_nonneg hw i) (packetWeight_nonneg hw j)
  rw [maxPD, maxPD, packet_per_scale h, packet_det_scale h, norm_mul, norm_mul,
    Complex.norm_of_nonneg hn, ← mul_max_of_nonneg _ _ hn]
  ring

theorem packet_price_transfer (h : Rescaling A B w)
    {L K : Matrix (Fin b) (Fin b) ℝ}
    (he : ∀ i j, L i j = packetWeight w i * K i j * packetWeight w j)
    (hle : K.permanent ≤ B.permanent.re) : L.permanent ≤ A.permanent.re := by
  rw [scaled_perm _ _ he, normalized_permanent h, Fintype.prod_prod_type, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← sq]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem allowance_scale {A B : Pack 5 b} {w : Fin b × Fin 5 → ℝ} (hB : B.PosSemidef)
    (h : Rescaling A B w) (i : Fin b) :
    allowance A i = packetWeight w i ^ 2 * allowance B i := by
  let c := packetWeight w i ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have he : c ^ (3/5 : ℝ) * c ^ (2/5 : ℝ) = c := by
    rcases hc.eq_or_lt with he|he
    · rw [← he, Real.zero_rpow (by norm_num : (3/5 : ℝ) ≠ 0), zero_mul]
    rw [← Real.rpow_add he, show (3/5:ℝ)+2/5=1 by norm_num, Real.rpow_one]
  rw [allowance, allowance, packetP_scale h, packetQ_scale h,
    Real.mul_rpow hc (packetP_nonneg hB i), Real.mul_rpow hc (packetQ_nonneg hB i),
    mul_max_of_nonneg _ _ hc]
  apply congrArg₂ max
  · change (c ^ (3/5 : ℝ) * _) * (c ^ (2/5 : ℝ) * _) = c * _
    rw [mul_mul_mul_comm,he]
  · unfold c
    ring

theorem quintic_scale {A B : Pack 5 b} {w : Fin b × Fin 5 → ℝ} (hB : B.PosSemidef)
    (h : Rescaling A B w) (hw : ∀ r, 0 ≤ w r) (i j : Fin b) :
    quinticPrice A i j = packetWeight w i * quinticPrice B i j * packetWeight w j := by
  by_cases hij : i = j
  · subst j
    rw [price_diagonal, price_diagonal, allowance_scale hB h]
    ring
  rw [price_off A hij, price_off B hij, price_scale h hw]

/-- This implication isolates the analytic input and has no nondegeneracy
restriction on the original Gram. -/
theorem quintic_of_balanced (hb : Five.BalancedBound) : QuinticFifthNorm := by
  rw [fifth_upper_iff]
  intro b _ A hA
  obtain ⟨B,w,hB,hu,hw,h⟩ := normalize_all hA
  have hl := packet_price_transfer h (quintic_scale hB h hw) (Five.unit_upper hb hB hu)
  exact (cast_mono hl).trans (real_cast (permanent_nonneg hA)).le

end Lieb
