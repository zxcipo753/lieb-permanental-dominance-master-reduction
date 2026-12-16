module

public import LiebMasterReductionLean.FiveSpectral
public import LiebMasterReductionLean.Envelope
public import LiebMasterReductionLean.Unsigned

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {b : ℕ}

theorem normalize_diag {n : ℕ} {G : Square n} (hG : G.PosSemidef)
    {q : ℝ} (eq : q = ∏ i, (G i i).re) (hq : 0 < q) :
    ∃ B : Square n, B.PosSemidef ∧ (∀ i, B i i = 1) ∧
      B.permanent.re = q⁻¹ * G.permanent.re ∧ B.det.re = q⁻¹ * G.det.re := by
  let d (i : Fin n) := (Real.sqrt (G i i).re)⁻¹
  let D : Square n := diagonal fun i => (d i : ℂ)
  let B := Dᴴ * G * D
  have had : Dᴴ = D := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D]
    · simp [D, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  have hBij (i j) : B i j = (d i : ℂ) * G i j * d j := by
    unfold B
    rw [had, show D = diagonal (fun i => (d i : ℂ)) from rfl, mul_diagonal, diagonal_mul]
  have hd (i : Fin n) : d i ^ 2 = (G i i).re⁻¹ := by
    unfold d
    rw [inv_pow, Real.sq_sqrt (Complex.nonneg_iff.mp (hG.diag_nonneg (i := i))).1]
  have hprod : (∏ i, (d i : ℂ)) ^ 2 = ((q⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Finset.prod_pow]
    simp_rw [hd, Finset.prod_inv_distrib, eq]
  have hterm (g : Perm (Fin n)) : term B g = ((q⁻¹ : ℝ) : ℂ) * term G g := by
    unfold term
    simp_rw [hBij]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp g (fun i => (d i : ℂ)),
      ← hprod]
    ring
  have hp : B.permanent = ((q⁻¹ : ℝ) : ℂ) * G.permanent := by
    rw [perm_rows, perm_rows, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => hterm g
  have he : B.det = ((q⁻¹ : ℝ) : ℂ) * G.det := by
    rw [← det_line, ← det_line, lineSum, lineSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hterm, mul_left_comm]
  refine ⟨B, hG.conjTranspose_mul_mul_same D, ?_, by simp [hp, Complex.mul_re],
    by simp [he, Complex.mul_re]⟩
  intro i
  have hn : (G i i).re ≠ 0 := Finset.prod_ne_zero_iff.mp (eq ▸ hq.ne' :
    ∏ j, (G j j).re ≠ 0) i (Finset.mem_univ _)
  calc
    _ = ((d i ^ 2 * (G i i).re : ℝ) : ℂ) := by
      rw [hBij, Complex.ofReal_mul, Complex.ofReal_pow, real_cast hG.diag_nonneg]
      ring
    _ = 1 := by rw [hd, inv_mul_cancel₀ hn, Complex.ofReal_one]

theorem fifth_threshold {A : Pack 5 b} (hA : A.PosSemidef) (i : Fin b)
    (hp : 11 * packetQ A i ≤ 5 * packetP A i) :
    40 * (block A i i).det.re ≤ 29 * packetQ A i := by
  rcases (packetQ_nonneg hA i).eq_or_lt with h|h
  · linarith [(packet_sandwich hA i).1]
  obtain ⟨B,hB,hu,hP,hD⟩ := normalize_diag (q := packetQ A i) (block_psd hA i) rfl h
  have hc : 11/5 ≤ B.permanent.re := by
    rw [hP, le_inv_mul_iff₀ h]
    unfold packetP at hp
    linarith only [hp]
  have hd := Five.unit_threshold hB hu hc
  rw [hD, inv_mul_le_iff₀ h] at hd
  linarith only [hd]

theorem fifth_allowance {A : Pack 5 b} (hA : A.PosSemidef) (i : Fin b) :
    fifthDiag A i ≤ allowance A i :=
  fifth_diag_bound hA i (fifth_threshold hA i)

theorem fifth_second_lower {A : Pack 5 b} (hA : A.PosSemidef) :
    (prices A fifth).permanent ≤ (movingMax A (allowance A)).permanent :=
  fifth_lower A _ (fifth_allowance hA)

theorem fifth_complete_at {A : Pack 5 b} (hA : A.PosSemidef)
    (h : ((movingMax A (allowance A)).permanent : ℂ) ≤ A.permanent) :
    fifthChain A (fifthDiag A) ∧ fifthChain A (allowance A) ∧
    ∀ d : Fin b → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
  have he (d : Fin b → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) :
      ((movingMax A d).permanent : ℂ) ≤ A.permanent :=
    (cast_mono (movingMax_mono A (fun i => (hd i).1) (fun i => (hd i).2))).trans h
  exact ⟨⟨fifth_first _, he _ (fun i => ⟨fifth_nonneg _, fifth_allowance hA i⟩)⟩,
    ⟨fifth_second_lower hA, h⟩, he⟩

theorem fifth_upper_iff : QuinticFifthNorm ↔
    ∀ b : ℕ, 1 ≤ b → ∀ A : Pack 5 b, A.PosSemidef →
      ((movingMax A (allowance A)).permanent : ℂ) ≤ A.permanent := by
  exact ⟨fun h b hb A hA => (h b hb A hA).2.1.2,
    fun h b hb A hA => fifth_complete_at hA (h b hb A hA)⟩

theorem fifth_special {A : Pack 5 b} (hA : A.PosSemidef)
    (hs : b = 1 ∨ ∀ g, 0 ≤ term A g) :
    fifthChain A (fifthDiag A) ∧ fifthChain A (allowance A) ∧
    ∀ d : Fin b → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent := by
  apply fifth_complete_at hA
  rcases hs with rfl|ht
  · exact (quintic_single hA).2 _ (fun _ => le_rfl)
  exact (quintic_noncancelling hA ht).2 _ (fun i =>
    ⟨(fifth_nonneg _).trans (fifth_allowance hA i), le_rfl⟩)

end Lieb
