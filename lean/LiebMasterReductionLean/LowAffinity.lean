module

public import LiebMasterReductionLean.LowLyapunov
public import LiebMasterReductionLean.ReciprocalGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d : ℕ}

/-- Complex-linear symmetric 4-tensor associated to a quartic packet X. -/
def tensorX (X : ArrayM d 3) (w : Fin 4 → Fin d) : ℂ :=
  star (Marginal.sym (Tilt.coeff X) w)

theorem tensorX_norm (X : ArrayM d 3) (w : Fin 4 → Fin d) :
    ‖tensorX X w‖ = ‖Marginal.sym (Tilt.coeff X) w‖ :=
  norm_star _

theorem tensorX_invariant (X : ArrayM d 3) (w : Fin 4 → Fin d) (σ : Perm (Fin 4)) :
    tensorX X (Marginal.move σ w) = tensorX X w :=
  congrArg star (Marginal.sym_invariant (Tilt.coeff X) w σ)

def sliceMat (X : ArrayM d 3) (p q : Fin d) : Square d :=
  Matrix.of fun a b => tensorX X ![a, b, p, q]

theorem sliceMat_transpose (X : ArrayM d 3) (p q : Fin d) :
    (sliceMat X p q)ᵀ = sliceMat X p q := by
  ext a b
  simp only [transpose_apply, sliceMat, of_apply]
  have h := tensorX_invariant X ![a, b, p, q] (Equiv.swap (0 : Fin 4) 1)
  refine Eq.trans ?_ h
  congr 1
  funext k
  fin_cases k <;> rfl

theorem moment_eq_sym_normSq {K : Type} [Fintype K] [DecidableEq K]
    (f : (K → Fin d) → ℂ) {w : (K → Fin d) → ℝ}
    (hs : ∀ σ : Perm K, ∀ x, w (Marginal.move σ x) = w x) :
    (Fintype.card (Perm K) : ℝ) * (Marginal.moment f w).re =
      ∑ x, w x * ‖Marginal.sym f x‖ ^ 2 := by
  have he (σ : Perm K) : Marginal.moment f w =
      ∑ x, (w x : ℂ) * (f (Marginal.move σ x) * star (Marginal.sym f x)) := by
    rw [Marginal.moment,
      ← Equiv.sum_comp (Marginal.move σ) (fun x => (w x : ℂ) * (f x * star (Marginal.sym f x)))]
    simp_rw [hs, Marginal.sym_invariant]
  have hsum : (∑ _ : Perm K, Marginal.moment f w).re = ∑ x, w x * ‖Marginal.sym f x‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun σ _ => he σ), Finset.sum_comm, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    change ((w x : ℂ) * (Marginal.sym f x * star (Marginal.sym f x))).re = _
    rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simpa [nsmul_eq_mul] using hsum

theorem two_slot_amgm (X : ArrayM d 3) (u : Fin d → ℝ) :
    24 * (Xᴴ * diagReal u * X).permanent.re ≤
      ∑ w : Fin 4 → Fin d, u (w 0) ^ 2 * u (w 1) ^ 2 * ‖tensorX X w‖ ^ 2 := by
  let wL : (Fin 4 → Fin d) → ℝ := fun w => 12 * ∏ r : Fin 4, u (w r)
  let wR : (Fin 4 → Fin d) → ℝ := fun w =>
    ∑ r : Fin 4, ∑ s ∈ Finset.univ.erase r, u (w r) ^ 2 * u (w s) ^ 2
  have hwL : ∀ σ : Perm (Fin 4), ∀ w, wL (Marginal.move σ w) = wL w := by
    intro σ w
    exact congrArg (12 * ·) (Equiv.prod_comp σ.symm (fun r => u (w r)))
  have hwR : ∀ σ : Perm (Fin 4), ∀ w, wR (Marginal.move σ w) = wR w := by
    intro σ w
    dsimp only [wR, Marginal.move]
    rw [← Equiv.sum_comp σ.symm (fun r => ∑ s ∈ Finset.univ.erase r, u (w r) ^ 2 * u (w s) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he (g : Fin 4 → ℝ) (i : Fin 4) :
        ∑ s ∈ Finset.univ.erase i, g s = (∑ s, g s) - g i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    rw [he, he]
    congr 1
    exact Equiv.sum_comp σ.symm (fun s => u (w (σ.symm r)) ^ 2 * u (w s) ^ 2)
  have hle : ∀ w, wL w ≤ wR w := by
    intro w
    dsimp only [wL, wR]
    simp only [Fin.prod_univ_four, Fin.sum_univ_four]
    have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    have s1 := sq_nonneg (u (w 0) * u (w 1) - u (w 2) * u (w 3))
    have s2 := sq_nonneg (u (w 0) * u (w 2) - u (w 1) * u (w 3))
    have s3 := sq_nonneg (u (w 0) * u (w 3) - u (w 1) * u (w 2))
    linarith
  have hm := Marginal.moment_mono (Tilt.coeff X) hwL hwR hle
  have hL : (Marginal.moment (Tilt.coeff X) wL).re = 12 * (Xᴴ * diagReal u * X).permanent.re := by
    have h1 : Marginal.moment (Tilt.coeff X) wL =
        (12 : ℂ) * Marginal.moment (Tilt.coeff X) (fun w => ∏ r, u (w r)) :=
      Marginal.moment_scale _ _ 12
    rw [h1, Marginal.diagonal_moment]
    simp
  have hR : 24 * (Marginal.moment (Tilt.coeff X) wR).re =
      12 * ∑ w : Fin 4 → Fin d, u (w 0) ^ 2 * u (w 1) ^ 2 * ‖tensorX X w‖ ^ 2 := by
    have hcard : (Fintype.card (Perm (Fin 4)) : ℝ) = 24 := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
    rw [← hcard, moment_eq_sym_normSq (Tilt.coeff X) hwR]
    simp_rw [← tensorX_norm]
    simp only [wR, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hpair (r s : Fin 4) (hrs : r ≠ s) :
        ∑ w : Fin 4 → Fin d, u (w r) ^ 2 * u (w s) ^ 2 * ‖tensorX X w‖ ^ 2 =
        ∑ w : Fin 4 → Fin d, u (w 0) ^ 2 * u (w 1) ^ 2 * ‖tensorX X w‖ ^ 2 := by
      have hex : ∃ σ : Perm (Fin 4), σ 0 = r ∧ σ 1 = s := by
        fin_cases r <;> fin_cases s <;> try exact absurd rfl hrs
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3 * Equiv.swap 0 1, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3, by decide, by decide⟩
        · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, by decide⟩
      obtain ⟨σ, h0, h1⟩ := hex
      have h0' : σ.symm r = 0 := by rw [← h0, Equiv.symm_apply_apply]
      have h1' : σ.symm s = 1 := by rw [← h1, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp (Marginal.move σ)
        (fun w => u (w r) ^ 2 * u (w s) ^ 2 * ‖tensorX X w‖ ^ 2)]
      refine Finset.sum_congr rfl fun w _ => ?_
      change u (w (σ.symm r)) ^ 2 * u (w (σ.symm s)) ^ 2 * ‖tensorX X (Marginal.move σ w)‖ ^ 2 = _
      rw [h0', h1', tensorX_invariant]
    have hinner (r : Fin 4) :
        ∑ w : Fin 4 → Fin d, ∑ s ∈ Finset.univ.erase r,
            u (w r) ^ 2 * u (w s) ^ 2 * ‖tensorX X w‖ ^ 2 =
          3 * ∑ w : Fin 4 → Fin d, u (w 0) ^ 2 * u (w 1) ^ 2 * ‖tensorX X w‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_congr (s₁ := Finset.univ.erase r) rfl
        (fun s hs => hpair r s (Finset.mem_erase.mp hs).1.symm),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

def fin4Equiv : (Fin 4 → Fin d) ≃ Fin d × Fin d × Fin d × Fin d where
  toFun w := (w 0, w 1, w 2, w 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv w := by funext k; fin_cases k <;> rfl
  right_inv _ := rfl

theorem fin4Equiv_symm_eq (a b p q : Fin d) :
    (fin4Equiv (d := d)).symm (a, b, p, q) = ![a, b, p, q] := rfl

theorem fin4_val_0 (a b p q : Fin d) : (![a, b, p, q] : Fin 4 → Fin d) 0 = a := rfl
theorem fin4_val_1 (a b p q : Fin d) : (![a, b, p, q] : Fin 4 → Fin d) 1 = b := rfl
theorem fin4_val_2 (a b p q : Fin d) : (![a, b, p, q] : Fin 4 → Fin d) 2 = p := rfl
theorem fin4_val_3 (a b p q : Fin d) : (![a, b, p, q] : Fin 4 → Fin d) 3 = q := rfl

theorem sum_fin4 {α : Type} [AddCommMonoid α] (f : (Fin 4 → Fin d) → α) :
    ∑ w : Fin 4 → Fin d, f w =
      ∑ a : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d, f ![a, b, p, q] := by
  rw [← Equiv.sum_comp (fin4Equiv (d := d)).symm f]
  simp only [Fintype.sum_prod_type, fin4Equiv_symm_eq]

theorem tensorX_rotate (U : Square d) (X : ArrayM d 3) (w : Fin 4 → Fin d) :
    tensorX (Uᴴ * X) w = ∑ r : Fin 4 → Fin d, (∏ k : Fin 4, Uᴴ (w k) (r k)) * tensorX X r := by
  have hstar_coeff (Z : ArrayM d 3) (x : Fin 4 → Fin d) :
      star (Tilt.coeff Z x) = ∏ k : Fin 4, Z (x k) k := by
    simp [Tilt.coeff, star_prod]
  have hcoeff (x : Fin 4 → Fin d) :
      star (Tilt.coeff (Uᴴ * X) x) =
      ∑ r : Fin 4 → Fin d, (∏ k : Fin 4, Uᴴ (x k) (r k)) * star (Tilt.coeff X r) := by
    simp only [hstar_coeff, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  unfold tensorX Marginal.sym
  rw [star_sum]
  simp_rw [hcoeff]
  have hstep (σ : Perm (Fin 4)) :
      ∑ r : Fin 4 → Fin d, (∏ k : Fin 4, Uᴴ (Marginal.move σ w k) (r k)) * star (Tilt.coeff X r) =
      ∑ r : Fin 4 → Fin d, (∏ k : Fin 4, Uᴴ (w k) (r k)) * star (Tilt.coeff X (Marginal.move σ r)) := by
    rw [← Equiv.sum_comp (Marginal.move σ)
      (fun r => (∏ k : Fin 4, Uᴴ (Marginal.move σ w k) (r k)) * star (Tilt.coeff X r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    exact Equiv.prod_comp σ.symm (fun k => Uᴴ (w k) (r k))
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, ← star_sum]

theorem two_slot_trace (X : ArrayM d 3) {V : Square d} (hV : V * Vᴴ = 1) (v : Fin d → ℝ) :
    let K := V * diagReal v * Vᴴ
    ∑ w : Fin 4 → Fin d, v (w 0) * v (w 1) * ‖tensorX (Vᴴ * X) w‖ ^ 2 =
      ∑ p, ∑ q, (K * sliceMat X p q * conjMat K * (sliceMat X p q)ᴴ).trace.re := by
  intro K
  have hK : Kᴴ = K := by
    simp only [K, conjTranspose_mul, conjTranspose_conjTranspose, (diagReal_isHermitian v).eq,
      Matrix.mul_assoc]
  have hcast :
      ((∑ w : Fin 4 → Fin d, v (w 0) * v (w 1) * ‖tensorX (Vᴴ * X) w‖ ^ 2 : ℝ) : ℂ) =
      ∑ p, ∑ q, (K * sliceMat X p q * conjMat K * (sliceMat X p q)ᴴ).trace := by
    have hL :
        ((∑ w : Fin 4 → Fin d, v (w 0) * v (w 1) * ‖tensorX (Vᴴ * X) w‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : Fin 4 → Fin d, (v (w 0) : ℂ) * (v (w 1) : ℂ) *
          (tensorX (Vᴴ * X) w * star (tensorX (Vᴴ * X) w)) := by
      push_cast
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        ← Complex.star_def]
    rw [hL]
    simp_rw [tensorX_rotate V X, star_sum, star_mul, star_prod, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ w : Fin 4 → Fin d, ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
          (v (w 0) : ℂ) * (v (w 1) : ℂ) *
            ((∏ k, Vᴴ (w k) (r k)) * tensorX X r *
              (star (tensorX X s) * ∏ k, star (Vᴴ (w k) (s k)))) =
        ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
          (tensorX X r * star (tensorX X s)) *
            ∑ w : Fin 4 → Fin d,
              ((v (w 0) : ℂ) * Vᴴ (w 0) (r 0) * star (Vᴴ (w 0) (s 0))) *
              ((v (w 1) : ℂ) * Vᴴ (w 1) (r 1) * star (Vᴴ (w 1) (s 1))) *
              (Vᴴ (w 2) (r 2) * star (Vᴴ (w 2) (s 2))) *
              (Vᴴ (w 3) (r 3) * star (Vᴴ (w 3) (s 3))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Fin.prod_univ_four]
      ring
    rw [hswap]
    have hK_entry (a b : Fin d) :
        ∑ x : Fin d, (v x : ℂ) * Vᴴ x a * star (Vᴴ x b) = K b a := by
      rw [show K b a = (V * diagReal v * Vᴴ) b a from rfl, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [diagReal, mul_diagonal, conjTranspose_apply, conjTranspose_apply, star_star]
      ring
    have hI_entry (a b : Fin d) :
        ∑ x : Fin d, Vᴴ x a * star (Vᴴ x b) = if b = a then 1 else 0 := by
      have h1 := congrArg (fun M : Square d => M b a) hV
      simp only [Matrix.mul_apply, conjTranspose_apply, star_star, Matrix.one_apply] at h1 ⊢
      rw [← h1]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hfactor (r s : Fin 4 → Fin d) :
        ∑ w : Fin 4 → Fin d,
            ((v (w 0) : ℂ) * Vᴴ (w 0) (r 0) * star (Vᴴ (w 0) (s 0))) *
            ((v (w 1) : ℂ) * Vᴴ (w 1) (r 1) * star (Vᴴ (w 1) (s 1))) *
            (Vᴴ (w 2) (r 2) * star (Vᴴ (w 2) (s 2))) *
            (Vᴴ (w 3) (r 3) * star (Vᴴ (w 3) (s 3))) =
          K (s 0) (r 0) * K (s 1) (r 1) *
            (if s 2 = r 2 then (1 : ℂ) else 0) * (if s 3 = r 3 then (1 : ℂ) else 0) := by
      rw [sum_fin4]
      simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
      have s3 (a b p : Fin d) :
          ∑ q : Fin d,
            ((v a : ℂ) * Vᴴ a (r 0) * star (Vᴴ a (s 0))) *
            ((v b : ℂ) * Vᴴ b (r 1) * star (Vᴴ b (s 1))) *
            (Vᴴ p (r 2) * star (Vᴴ p (s 2))) *
            (Vᴴ q (r 3) * star (Vᴴ q (s 3))) =
          ((v a : ℂ) * Vᴴ a (r 0) * star (Vᴴ a (s 0))) *
          ((v b : ℂ) * Vᴴ b (r 1) * star (Vᴴ b (s 1))) *
          (Vᴴ p (r 2) * star (Vᴴ p (s 2))) * (if s 3 = r 3 then (1 : ℂ) else 0) := by
        rw [← Finset.mul_sum, hI_entry]
      simp_rw [s3, ← Finset.sum_mul]
      have s2 (a b : Fin d) :
          ∑ p : Fin d,
            ((v a : ℂ) * Vᴴ a (r 0) * star (Vᴴ a (s 0))) *
            ((v b : ℂ) * Vᴴ b (r 1) * star (Vᴴ b (s 1))) *
            (Vᴴ p (r 2) * star (Vᴴ p (s 2))) =
          ((v a : ℂ) * Vᴴ a (r 0) * star (Vᴴ a (s 0))) *
          ((v b : ℂ) * Vᴴ b (r 1) * star (Vᴴ b (s 1))) * (if s 2 = r 2 then (1 : ℂ) else 0) := by
        rw [← Finset.mul_sum, hI_entry]
      simp_rw [s2, ← Finset.sum_mul]
      have s1 (a : Fin d) :
          ∑ b : Fin d,
            ((v a : ℂ) * Vᴴ a (r 0) * star (Vᴴ a (s 0))) *
            ((v b : ℂ) * Vᴴ b (r 1) * star (Vᴴ b (s 1))) =
          ((v a : ℂ) * Vᴴ a (r 0) * star (Vᴴ a (s 0))) * K (s 1) (r 1) := by
        rw [← Finset.mul_sum, hK_entry]
      simp_rw [s1, ← Finset.sum_mul, hK_entry]
    simp_rw [hfactor]
    rw [sum_fin4]
    have hinner (a b p q : Fin d) :
        ∑ s : Fin 4 → Fin d,
            (tensorX X ![a, b, p, q] * star (tensorX X s)) *
              (K (s 0) a * K (s 1) b *
                (if s 2 = p then (1 : ℂ) else 0) * (if s 3 = q then (1 : ℂ) else 0)) =
          ∑ a' : Fin d, ∑ b' : Fin d,
            K a' a * tensorX X ![a, b, p, q] * conjMat K b b' * star (tensorX X ![a', b', p, q]) := by
      rw [sum_fin4]
      simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp only [ite_true, mul_one]
          have hKb : K b' b = conjMat K b b' := by
            have h1 := congrArg (fun M : Square d => M b' b) hK.symm
            simpa [conjMat, conjTranspose_apply] using h1
          rw [hKb]; ring
        · intro q' _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro p' _ hp; refine Finset.sum_eq_zero fun q' _ => by simp [hp]
      · intro h; exact absurd (Finset.mem_univ p) h
    have hrewrite :
        ∑ a : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          ∑ s : Fin 4 → Fin d,
            (tensorX X ![a, b, p, q] * star (tensorX X s)) *
              (K (s 0) (![a, b, p, q] 0) * K (s 1) (![a, b, p, q] 1) *
                (if s 2 = ![a, b, p, q] 2 then (1 : ℂ) else 0) *
                (if s 3 = ![a, b, p, q] 3 then (1 : ℂ) else 0)) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          ∑ a' : Fin d, ∑ b' : Fin d,
            K a' a * tensorX X ![a, b, p, q] * conjMat K b b' * star (tensorX X ![a', b', p, q]) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hinner a b p q
    rw [hrewrite]
    trans ∑ p : Fin d, ∑ q : Fin d, ∑ a' : Fin d, ∑ b' : Fin d, ∑ b : Fin d, ∑ a : Fin d,
        K a' a * tensorX X ![a, b, p, q] * conjMat K b b' * star (tensorX X ![a', b', p, q])
    · -- LHS is ∑ a, ∑ b, ∑ p, ∑ q, ∑ a', ∑ b'
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, sliceMat, of_apply,
        conjTranspose_apply, Finset.sum_mul]
  have hre := congrArg Complex.re hcast
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

def oneGram (X : ArrayM d 3) : Square d :=
  ∑ p : Fin d, ∑ q : Fin d, sliceMat X p q * (sliceMat X p q)ᴴ

theorem oneGram_isHermitian (X : ArrayM d 3) : (oneGram X).IsHermitian := by
  change (oneGram X)ᴴ = oneGram X
  simp only [oneGram, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

theorem oneGram_rotate {U : Square d} (hU : U * Uᴴ = 1) (X : ArrayM d 3) :
    oneGram (Uᴴ * X) = Uᴴ * oneGram X * U := by
  ext a a'
  have hI (x y : Fin d) : ∑ k : Fin d, Uᴴ k x * star (Uᴴ k y) = if y = x then 1 else 0 := by
    have h1 := congrArg (fun M : Square d => M y x) hU
    simp only [Matrix.mul_apply, conjTranspose_apply, star_star, Matrix.one_apply] at h1 ⊢
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [oneGram, Matrix.sum_apply, Matrix.mul_apply, sliceMat, of_apply, conjTranspose_apply]
  simp_rw [tensorX_rotate U X, star_sum, star_mul, star_prod, Finset.sum_mul, Finset.mul_sum]
  trans ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
      (tensorX X r * star (tensorX X s)) *
        (Uᴴ a (r 0) * star (Uᴴ a' (s 0))) *
        (if s 1 = r 1 then (1 : ℂ) else 0) *
        (if s 2 = r 2 then (1 : ℂ) else 0) *
        (if s 3 = r 3 then (1 : ℂ) else 0)
  · have hsimp :
        ∑ p : Fin d, ∑ q : Fin d, ∑ b : Fin d, ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
          (∏ k : Fin 4, Uᴴ (![a, b, p, q] k) (r k)) * tensorX X r *
            (star (tensorX X s) * ∏ k : Fin 4, star (Uᴴ (![a', b, p, q] k) (s k))) =
        ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
          (tensorX X r * star (tensorX X s)) *
            (Uᴴ a (r 0) * star (Uᴴ a' (s 0))) *
            (∑ b : Fin d, Uᴴ b (r 1) * star (Uᴴ b (s 1))) *
            (∑ p : Fin d, Uᴴ p (r 2) * star (Uᴴ p (s 2))) *
            (∑ q : Fin d, Uᴴ q (r 3) * star (Uᴴ q (s 3))) := by
      have hterm (p q b : Fin d) (r s : Fin 4 → Fin d) :
          (∏ k : Fin 4, Uᴴ (![a, b, p, q] k) (r k)) * tensorX X r *
            (star (tensorX X s) * ∏ k : Fin 4, star (Uᴴ (![a', b, p, q] k) (s k))) =
          (tensorX X r * star (tensorX X s)) *
            (Uᴴ a (r 0) * star (Uᴴ a' (s 0))) *
            (Uᴴ b (r 1) * star (Uᴴ b (s 1))) *
            (Uᴴ p (r 2) * star (Uᴴ p (s 2))) *
            (Uᴴ q (r 3) * star (Uᴴ q (s 3))) := by
        rw [Fin.prod_univ_four, Fin.prod_univ_four]
        change (Uᴴ a (r 0) * Uᴴ b (r 1) * Uᴴ p (r 2) * Uᴴ q (r 3)) * tensorX X r *
            (star (tensorX X s) *
              (star (Uᴴ a' (s 0)) * star (Uᴴ b (s 1)) * star (Uᴴ p (s 2)) * star (Uᴴ q (s 3)))) = _
        ring
      have hrew1 :
          ∑ p : Fin d, ∑ q : Fin d, ∑ b : Fin d, ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
            (∏ k : Fin 4, Uᴴ (![a, b, p, q] k) (r k)) * tensorX X r *
              (star (tensorX X s) * ∏ k : Fin 4, star (Uᴴ (![a', b, p, q] k) (s k))) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ b : Fin d, ∑ r : Fin 4 → Fin d, ∑ s : Fin 4 → Fin d,
            (tensorX X r * star (tensorX X s)) *
              (Uᴴ a (r 0) * star (Uᴴ a' (s 0))) *
              (Uᴴ b (r 1) * star (Uᴴ b (s 1))) *
              (Uᴴ p (r 2) * star (Uᴴ p (s 2))) *
              (Uᴴ q (r 3) * star (Uᴴ q (s 3))) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun s _ => hterm p q b r s
      rw [hrew1]
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      conv_lhs => arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
    rw [hsimp]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hI (r 1) (s 1), hI (r 2) (s 2), hI (r 3) (s 3)]
  · rw [sum_fin4]
    have hinner (x0 x1 x2 x3 : Fin d) :
        ∑ s : Fin 4 → Fin d,
          (tensorX X ![x0, x1, x2, x3] * star (tensorX X s)) *
            (Uᴴ a x0 * star (Uᴴ a' (s 0))) *
            (if s 1 = x1 then (1 : ℂ) else 0) *
            (if s 2 = x2 then (1 : ℂ) else 0) *
            (if s 3 = x3 then (1 : ℂ) else 0) =
        ∑ y0 : Fin d,
          Uᴴ a x0 * (tensorX X ![x0, x1, x2, x3] * star (tensorX X ![y0, x1, x2, x3])) *
            U y0 a' := by
      rw [sum_fin4]
      simp only [fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
      refine Finset.sum_congr rfl fun y0 _ => ?_
      rw [Finset.sum_eq_single x1]
      · rw [Finset.sum_eq_single x2]
        · rw [Finset.sum_eq_single x3]
          · simp only [ite_true, mul_one, conjTranspose_apply, star_star]; ring
          · intro y3 _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ x3) h
        · intro y2 _ hy; refine Finset.sum_eq_zero fun y3 _ => by simp [hy]
        · intro h; exact absurd (Finset.mem_univ x2) h
      · intro y1 _ hy; refine Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun y3 _ => by simp [hy]
      · intro h; exact absurd (Finset.mem_univ x1) h
    have hrew :
        ∑ x0 : Fin d, ∑ x1 : Fin d, ∑ x2 : Fin d, ∑ x3 : Fin d,
          ∑ s : Fin 4 → Fin d,
            (tensorX X ![x0, x1, x2, x3] * star (tensorX X s)) *
              (Uᴴ a (![x0, x1, x2, x3] 0) * star (Uᴴ a' (s 0))) *
              (if s 1 = ![x0, x1, x2, x3] 1 then (1 : ℂ) else 0) *
              (if s 2 = ![x0, x1, x2, x3] 2 then (1 : ℂ) else 0) *
              (if s 3 = ![x0, x1, x2, x3] 3 then (1 : ℂ) else 0) =
        ∑ x0 : Fin d, ∑ x1 : Fin d, ∑ x2 : Fin d, ∑ x3 : Fin d,
          ∑ y0 : Fin d,
            Uᴴ a x0 * (tensorX X ![x0, x1, x2, x3] * star (tensorX X ![y0, x1, x2, x3])) *
              U y0 a' :=
      Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
        Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => hinner x0 x1 x2 x3
    rw [hrew]
    simp only [Finset.sum_mul]
    -- LHS is ∑ x0, ∑ x1, ∑ x2, ∑ x3, ∑ y0
    -- RHS is ∑ y0, ∑ x0, ∑ p, ∑ q, ∑ b
    conv_lhs =>
      arg 2; ext x0; arg 2; ext x1; arg 2; ext x2; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x0; arg 2; ext x1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x0; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    refine Finset.sum_congr rfl fun x1 _ => by rw [conjTranspose_apply]

theorem oneGram_diag_re (X : ArrayM d 3) (a : Fin d) :
    (oneGram X a a).re = 6 * (Marginal.density X a a).re := by
  let u : Fin d → ℝ := Pi.single a 1
  have hm := Marginal.marked_trace X u
  have htr : (diagReal u * Marginal.density X).trace = Marginal.density X a a := by
    rw [Matrix.trace, Finset.sum_eq_single a]
    · simp [diagReal, diagonal_mul, u]
    · intro i _ hi; simp [diagReal, diagonal_mul, u, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [htr] at hm
  let w : (Fin 4 → Fin d) → ℝ := fun x => ∑ i : Fin 4, u (x i)
  have hw : ∀ σ : Perm (Fin 4), ∀ x, w (Marginal.move σ x) = w x := fun σ x =>
    Equiv.sum_comp σ.symm (fun i => u (x i))
  have hcard : (Fintype.card (Perm (Fin 4)) : ℝ) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
  have h24 := moment_eq_sym_normSq (Tilt.coeff X) hw
  rw [hcard, hm] at h24
  simp_rw [← tensorX_norm] at h24
  have hslot (i : Fin 4) :
      ∑ x : Fin 4 → Fin d, u (x i) * ‖tensorX X x‖ ^ 2 =
      ∑ x : Fin 4 → Fin d, u (x 0) * ‖tensorX X x‖ ^ 2 := by
    let σ := Equiv.swap (0 : Fin 4) i
    rw [← Equiv.sum_comp (Marginal.move σ) (fun x => u (x i) * ‖tensorX X x‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change u (x (σ.symm i)) * ‖tensorX X (Marginal.move σ x)‖ ^ 2 = _
    rw [Equiv.symm_swap, Equiv.swap_apply_right, tensorX_invariant]
  have hsum : ∑ x : Fin 4 → Fin d, w x * ‖tensorX X x‖ ^ 2 =
      4 * ∑ x : Fin 4 → Fin d, u (x 0) * ‖tensorX X x‖ ^ 2 := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hslot]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hone : (oneGram X a a).re = ∑ x : Fin 4 → Fin d, u (x 0) * ‖tensorX X x‖ ^ 2 := by
    rw [sum_fin4]
    simp only [fin4_val_0]
    rw [Finset.sum_eq_single a]
    · simp only [u, Pi.single_eq_same, one_mul]
      simp only [oneGram, Matrix.sum_apply, Matrix.mul_apply, sliceMat, of_apply,
        conjTranspose_apply, Complex.re_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · intro i _ hi; refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p _ =>
        Finset.sum_eq_zero fun q _ => by simp [u, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  linarith

theorem density_rotate_eq {U : Square d} (hU : U * Uᴴ = 1) (X : ArrayM d 3) :
    Marginal.density (Uᴴ * X) = Uᴴ * Marginal.density X * U := by
  rw [Marginal.density, Marginal.density, Marginal.rotate_gram _ _ hU, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem oneGram_eq_density (X : ArrayM d 3) :
    oneGram X = (6 : ℂ) • Marginal.density X := by
  let M : Square d := oneGram X - (6 : ℂ) • Marginal.density X
  have hM : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, conjTranspose_sub, conjTranspose_smul, (oneGram_isHermitian X).eq,
      (density_psd X).isHermitian.eq, star_ofNat]
  let V := hM.eigenvectorUnitary
  let U : Square d := V.val
  let ev := hM.eigenvalues
  have hspec : M = U * diagReal ev * Uᴴ := hM.spectral_theorem
  have hdiag : diagReal ev = Uᴴ * M * U := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [show Uᴴ * U = 1 from V.property.1, Matrix.mul_one,
      ← Matrix.mul_assoc Uᴴ U, show Uᴴ * U = 1 from V.property.1, Matrix.one_mul]
  have hrot : Uᴴ * M * U = oneGram (Uᴴ * X) - (6 : ℂ) • Marginal.density (Uᴴ * X) := by
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [oneGram_rotate V.property.2 X, density_rotate_eq V.property.2 X]
  have hev0 : ∀ k, ev k = 0 := by
    intro k
    have hk := congrArg (fun A : Square d => (A k k).re) (hdiag.trans hrot)
    simp only [diagReal, diagonal_apply_eq, Complex.ofReal_re, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at hk
    linarith [oneGram_diag_re (Uᴴ * X) k]
  have hM0 : M = 0 := by
    rw [hspec, show diagReal ev = 0 by ext i j; by_cases h : i = j <;> simp [diagReal, h, hev0]]
    simp
  exact sub_eq_zero.mp hM0

theorem lyap_perm_bound (X : ArrayM d 3) (P : Trial d) {px : ℝ} (hpx : 0 < px)
    (hP : P.T = ((px⁻¹ : ℝ) : ℂ) • Marginal.density X)
    {e : Fin d → ℝ} (he : ∀ k, 0 < e k)
    {D : Square d} (hD : D.PosDef) :
    let K := D * D
    (Xᴴ * D * X).permanent.re ≤
      px * ((1 / 4 : ℝ) * ∑ k, (P.t k / e k) *
        (((P.U.valᴴ * K * P.U.val) * diagReal e * (P.U.valᴴ * K * P.U.val)) k k).re) := by
  intro K
  have hD_psd : D.PosSemidef := hD.posSemidef
  obtain ⟨PD, hPD⟩ := Trial.of_psd hD_psd
  let U : Square d := P.U.val
  let V : Square d := Uᴴ * PD.U.val
  have hU1 : Uᴴ * U = 1 := P.U.property.1
  have hU2 : U * Uᴴ = 1 := P.U.property.2
  have hV2 : V * Vᴴ = 1 := by
    simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc PD.U.val PD.U.valᴴ, show PD.U.val * PD.U.valᴴ = 1 from PD.U.property.2,
      Matrix.one_mul, hU1]
  let X' : ArrayM d 3 := Uᴴ * X
  let K' : Square d := Uᴴ * K * U
  have hK'_eq : K' = V * diagReal (fun k => PD.t k ^ 2) * Vᴴ := by
    have hK : K = PD.mat (fun k => PD.t k ^ 2) := by
      dsimp only [K]
      rw [← hPD, Trial.T, product_mat]
      congr 1; funext k; ring
    simp only [K', V, hK, Trial.mat, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hK'_herm : K'.IsHermitian := by
    rw [hK'_eq]
    change (V * diagReal (fun k => PD.t k ^ 2) * Vᴴ)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, (diagReal_isHermitian _).eq,
      Matrix.mul_assoc]
  have hrotD : Xᴴ * D * X = (Vᴴ * X')ᴴ * diagReal PD.t * (Vᴴ * X') := by
    have hD_eq : D = PD.U.val * diagReal PD.t * PD.U.valᴴ := hPD.symm
    have hVX : Vᴴ * X' = PD.U.valᴴ * X := by
      simp only [V, X', conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    rw [hVX, hD_eq, Marginal.rotate_metric]
  have hamgm : 24 * (Xᴴ * D * X).permanent.re ≤
      ∑ p, ∑ q, (K' * sliceMat X' p q * conjMat K' * (sliceMat X' p q)ᴴ).trace.re := by
    rw [hrotD]
    exact (two_slot_amgm (Vᴴ * X') PD.t).trans_eq (by
      have ht := two_slot_trace X' hV2 (fun k => PD.t k ^ 2)
      dsimp only at ht
      rwa [← hK'_eq] at ht)
  have hlyap :
      ∑ p, ∑ q, (K' * sliceMat X' p q * conjMat K' * (sliceMat X' p q)ᴴ).trace.re ≤
      (1 / 2 : ℝ) * (lyapH e K' * oneGram X').trace.re +
      (1 / 2 : ℝ) * (conjMat (lyapH e K') * conjMat (oneGram X')).trace.re := by
    have h1 : ∀ p q,
        (K' * sliceMat X' p q * conjMat K' * (sliceMat X' p q)ᴴ).trace.re ≤
        (1 / 2 : ℝ) * (lyapH e K' * sliceMat X' p q * (sliceMat X' p q)ᴴ).trace.re +
        (1 / 2 : ℝ) * (conjMat (lyapH e K') * (sliceMat X' p q)ᴴ * sliceMat X' p q).trace.re := by
      intro p q
      have hq := lyapQ_nonneg he hK'_herm (sliceMat X' p q)
      unfold lyapQ at hq
      linarith
    have hsum :
        ∑ p : Fin d, ∑ q : Fin d, (K' * sliceMat X' p q * conjMat K' * (sliceMat X' p q)ᴴ).trace.re ≤
        ∑ p : Fin d, ∑ q : Fin d,
          ((1 / 2 : ℝ) * (lyapH e K' * sliceMat X' p q * (sliceMat X' p q)ᴴ).trace.re +
           (1 / 2 : ℝ) * (conjMat (lyapH e K') * (sliceMat X' p q)ᴴ * sliceMat X' p q).trace.re) :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q
    refine hsum.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconj_one : conjMat (oneGram X') =
        ∑ p : Fin d, ∑ q : Fin d, (sliceMat X' p q)ᴴ * sliceMat X' p q := by
      have hterm (p q : Fin d) :
          conjMat (sliceMat X' p q * (sliceMat X' p q)ᴴ) =
          (sliceMat X' p q)ᴴ * sliceMat X' p q := by
        rw [conjMat_mul]
        have htr := sliceMat_transpose X' p q
        have h1 : conjMat (sliceMat X' p q) = (sliceMat X' p q)ᴴ := by
          ext i j
          have heq := congrArg (fun M : Square d => M j i) htr
          simp only [conjMat, map_apply, conjTranspose_apply, transpose_apply] at heq ⊢
          rw [heq]
        have h2 : conjMat (sliceMat X' p q)ᴴ = sliceMat X' p q := by
          ext i j
          have heq := congrArg (fun M : Square d => M i j) htr
          simp only [conjMat, map_apply, conjTranspose_apply, transpose_apply, star_star] at heq ⊢
          exact heq
        rw [h1, h2]
      ext i j
      simp only [oneGram, conjMat, map_apply, Matrix.sum_apply, star_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      exact congrArg (fun M : Square d => M i j) (hterm p q)
    have hL : (lyapH e K' * oneGram X').trace.re =
        ∑ p, ∑ q, (lyapH e K' * sliceMat X' p q * (sliceMat X' p q)ᴴ).trace.re := by
      unfold oneGram
      simp only [Matrix.mul_sum, trace_sum, Complex.re_sum, Matrix.mul_assoc]
    have hR : (conjMat (lyapH e K') * conjMat (oneGram X')).trace.re =
        ∑ p, ∑ q, (conjMat (lyapH e K') * (sliceMat X' p q)ᴴ * sliceMat X' p q).trace.re := by
      rw [hconj_one]
      simp only [Matrix.mul_sum, trace_sum, Complex.re_sum, Matrix.mul_assoc]
    rw [hL, hR]
  have hone : oneGram X' = diagReal (fun k => 6 * px * P.t k) := by
    rw [oneGram_eq_density, density_rotate_eq hU2]
    have hd : Marginal.density X = (px : ℂ) • P.T := by
      rw [hP, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpx.ne', Complex.ofReal_one,
        one_smul]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Trial.T, Trial.mat]
    simp only [Matrix.mul_assoc]
    rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    ext i j
    by_cases h : i = j <;> simp [diagReal, h]
  have htr_eval :
      (1 / 2 : ℝ) * (lyapH e K' * oneGram X').trace.re +
      (1 / 2 : ℝ) * (conjMat (lyapH e K') * conjMat (oneGram X')).trace.re =
      6 * px * ∑ k, (P.t k / e k) * ((K' * diagReal e * K') k k).re := by
    rw [hone, conjMat_diagReal]
    have hconj_tr (A : Square d) (v : Fin d → ℝ) :
        (conjMat A * diagReal v).trace.re = (A * diagReal v).trace.re := by
      simp only [Matrix.trace, diag_apply, diagReal, mul_diagonal, conjMat, map_apply,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.star_def, Complex.conj_re]
    rw [hconj_tr]
    have htr1 : (lyapH e K' * diagReal (fun k => 6 * px * P.t k)).trace.re =
        6 * px * ∑ k, (P.t k / e k) * ((K' * diagReal e * K') k k).re := by
      rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [diag_apply, diagReal, mul_diagonal, lyapH, of_apply]
      have hek : (e k : ℝ) ≠ 0 := (he k).ne'
      have h2e : ((e k + e k : ℝ) : ℂ) = (2 : ℂ) * (e k : ℂ) := by push_cast; ring
      rw [h2e, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0), div_eq_mul_inv,
        ← Complex.ofReal_inv, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    linarith
  have hcomb : 24 * (Xᴴ * D * X).permanent.re ≤
      6 * px * ∑ k, (P.t k / e k) * ((K' * diagReal e * K') k k).re :=
    hamgm.trans (hlyap.trans_eq htr_eval)
  linarith

theorem posDef_trial {M : Square d} (hM : M.PosDef) :
    ∃ P : Trial d, P.T = M ∧ ∀ k, 0 < P.t k := by
  obtain ⟨P, hP⟩ := Trial.of_psd hM.posSemidef
  refine ⟨P, hP, fun k => ?_⟩
  have hdiag : diagReal P.t = P.U.valᴴ * M * P.U.val := by
    rw [← hP, Trial.T, Trial.mat]
    simp only [Matrix.mul_assoc]
    rw [show P.U.valᴴ * P.U.val = 1 from P.U.property.1, Matrix.mul_one,
      ← Matrix.mul_assoc P.U.valᴴ P.U.val, show P.U.valᴴ * P.U.val = 1 from P.U.property.1,
      Matrix.one_mul]
  have hpd : (diagReal P.t).PosDef := by
    rw [hdiag]
    refine hM.conjTranspose_mul_mul_same ?_
    intro x y hxy
    have h1 := congrArg (P.U.valᴴ *ᵥ ·) hxy
    simpa only [mulVec_mulVec, show P.U.valᴴ * P.U.val = 1 from P.U.property.1, one_mulVec] using h1
  have hpos := posDef_diagonal_iff.mp hpd k
  exact (Complex.pos_iff.mp hpos).1

theorem trial_mat_one (P : Trial d) : P.mat (fun _ => (1 : ℝ)) = 1 := by
  rw [Trial.mat, show diagReal (fun _ : Fin d => (1 : ℝ)) = 1 by
    ext a b; by_cases h : a = b <;> simp [diagReal, Matrix.one_apply, h], Matrix.mul_one]
  exact P.U.property.2

theorem conj_diag_quad (P : Trial d) (M : Square d) (k : Fin d) :
    ((P.U.valᴴ * M * P.U.val) k k).re = quad M (vector P k) := by
  rw [quad, Matrix.mul_assoc, Matrix.mul_apply]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ => ?_)
  simp [vector, mulVec, dotProduct, Matrix.mul_apply, conjTranspose_apply]

/-- First part of (ov4): 4 * W_{ij} / √(P_i P_j) ≤ tr(√D_i √D_j). -/
theorem affinity_bound {b : ℕ} (X : Lists d 4 b) (i j : Fin b)
    (hi : 0 < packetP (Xᴴ * X) i) (hj : 0 < packetP (Xᴴ * X) j)
    (Pi Pj : Trial d)
    (hPi : Pi.T = (((packetP (Xᴴ * X) i)⁻¹ : ℝ) : ℂ) • Marginal.density (packet X i))
    (hPj : Pj.T = (((packetP (Xᴴ * X) j)⁻¹ : ℝ) : ℂ) • Marginal.density (packet X j)) :
    4 * reciprocal X i j / √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) ≤
      ∑ k, ∑ l, overlap Pi Pj k l * √(Pi.t k * Pj.t l) := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      4 * reciprocal X i j / √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) ≤
      (∑ k, ∑ l, overlap Pi Pj k l * √(Pi.t k * Pj.t l)) +
        ε * (4 * (∑ k, √(Pi.t k / 4) + ∑ l, √(Pj.t l / 4) + d)) := by
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    let e : Fin d → ℝ := fun k => √(Pi.t k / 4) + δ
    let f : Fin d → ℝ := fun l => √(Pj.t l / 4) + δ
    have he : ∀ k, 0 < e k := fun k => add_pos_of_nonneg_of_pos (sqrt_nonneg _) hδ
    have hf : ∀ l, 0 < f l := fun l => add_pos_of_nonneg_of_pos (sqrt_nonneg _) hδ
    let E := Pi.mat e
    let F := Pj.mat f
    let Ehalf := Pi.mat (fun k => √(e k))
    let Emhalf := Pi.mat (fun k => (√(e k))⁻¹)
    have hEhalf_herm : Ehalfᴴ = Ehalf := by
      simp only [Ehalf, Trial.mat, conjTranspose_mul, conjTranspose_conjTranspose,
        (diagReal_isHermitian _).eq, Matrix.mul_assoc]
    have hEmhalf_herm : Emhalfᴴ = Emhalf := by
      simp only [Emhalf, Trial.mat, conjTranspose_mul, conjTranspose_conjTranspose,
        (diagReal_isHermitian _).eq, Matrix.mul_assoc]
    have hE_mul : Ehalf * Ehalf = E := by
      rw [product_mat]; congr 1; funext k; exact mul_self_sqrt (he k).le
    have hE_inv1 : Ehalf * Emhalf = 1 := by
      rw [product_mat, show (fun k => √(e k) * (√(e k))⁻¹) = fun _ => (1 : ℝ) from
        funext fun k => mul_inv_cancel₀ (sqrt_pos.mpr (he k)).ne']
      exact trial_mat_one Pi
    have hE_inv2 : Emhalf * Ehalf = 1 := by
      rw [product_mat, show (fun k => (√(e k))⁻¹ * √(e k)) = fun _ => (1 : ℝ) from
        funext fun k => inv_mul_cancel₀ (sqrt_pos.mpr (he k)).ne']
      exact trial_mat_one Pi
    have hF_pd : F.PosDef := Marginal.metric_positive Pj.U.property.2 hf
    have hM_pd : (Ehalf * F * Ehalf).PosDef := by
      have h1 : Ehalf * F * Ehalf = Ehalfᴴ * F * Ehalf := by rw [hEhalf_herm]
      rw [h1]
      refine hF_pd.conjTranspose_mul_mul_same ?_
      intro x y hxy
      have := congrArg (Emhalf *ᵥ ·) hxy
      simpa only [mulVec_mulVec, hE_inv2, one_mulVec] using this
    obtain ⟨PM, hPM, hPM_pos⟩ := posDef_trial hM_pd
    let W := PM.mat (fun k => √(PM.t k))
    let Winv := PM.mat (fun k => (√(PM.t k))⁻¹)
    have hW_sq : W * W = Ehalf * F * Ehalf := by
      rw [product_mat]
      have h1 : (fun k => √(PM.t k) * √(PM.t k)) = PM.t :=
        funext fun k => mul_self_sqrt (hPM_pos k).le
      rw [h1]; exact hPM
    have hW_inv1 : W * Winv = 1 := by
      rw [product_mat, show (fun k => √(PM.t k) * (√(PM.t k))⁻¹) = fun _ => (1 : ℝ) from
        funext fun k => mul_inv_cancel₀ (sqrt_pos.mpr (hPM_pos k)).ne']
      exact trial_mat_one PM
    have hW_inv2 : Winv * W = 1 := by
      rw [product_mat, show (fun k => (√(PM.t k))⁻¹ * √(PM.t k)) = fun _ => (1 : ℝ) from
        funext fun k => inv_mul_cancel₀ (sqrt_pos.mpr (hPM_pos k)).ne']
      exact trial_mat_one PM
    have hW_pd : W.PosDef := Marginal.metric_positive PM.U.property.2 (fun k => sqrt_pos.mpr (hPM_pos k))
    let K := Emhalf * W * Emhalf
    let Kinv := Ehalf * Winv * Ehalf
    have hK_pd : K.PosDef := by
      have h1 : K = Emhalfᴴ * W * Emhalf := by rw [hEmhalf_herm]
      rw [h1]
      refine hW_pd.conjTranspose_mul_mul_same ?_
      intro x y hxy
      have := congrArg (Ehalf *ᵥ ·) hxy
      simpa only [mulVec_mulVec, hE_inv1, one_mulVec] using this
    have hKEK : K * E * K = F := by
      have h1 : Emhalf * E * Emhalf = 1 := by
        rw [← hE_mul, ← Matrix.mul_assoc Emhalf Ehalf Ehalf, hE_inv2, Matrix.one_mul, hE_inv1]
      calc K * E * K = Emhalf * W * (Emhalf * E * Emhalf) * W * Emhalf := by
            simp only [K, Matrix.mul_assoc]
        _ = Emhalf * (W * W) * Emhalf := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Emhalf * (Ehalf * F * Ehalf) * Emhalf := by rw [hW_sq]
        _ = (Emhalf * Ehalf) * F * (Ehalf * Emhalf) := by simp only [Matrix.mul_assoc]
        _ = F := by rw [hE_inv2, hE_inv1, Matrix.one_mul, Matrix.mul_one]
    have hKinvFKinv : Kinv * F * Kinv = E := by
      calc Kinv * F * Kinv = Ehalf * Winv * (Ehalf * F * Ehalf) * Winv * Ehalf := by
            simp only [Kinv, Matrix.mul_assoc]
        _ = Ehalf * Winv * (W * W) * Winv * Ehalf := by rw [hW_sq]
        _ = Ehalf * (Winv * W) * (W * Winv) * Ehalf := by simp only [Matrix.mul_assoc]
        _ = Ehalf * Ehalf := by rw [hW_inv2, hW_inv1, Matrix.mul_one, Matrix.mul_one]
        _ = E := hE_mul
    obtain ⟨PK, hPK, hPK_pos⟩ := posDef_trial hK_pd
    let D := PK.mat (fun k => √(PK.t k))
    have hD_pd : D.PosDef := Marginal.metric_positive PK.U.property.2 (fun k => sqrt_pos.mpr (hPK_pos k))
    have hD_sq : D * D = K := by
      rw [product_mat]
      have h1 : (fun k => √(PK.t k) * √(PK.t k)) = PK.t :=
        funext fun k => mul_self_sqrt (hPK_pos k).le
      rw [h1]; exact hPK
    have hDinv_eq : D⁻¹ = PK.mat (fun k => (√(PK.t k))⁻¹) :=
      Marginal.metric_inverse PK.U.property.2 PK.U.property.1 (fun k => sqrt_pos.mpr (hPK_pos k))
    have hDinvD : D⁻¹ * D = 1 := by
      rw [hDinv_eq, product_mat, show (fun k => (√(PK.t k))⁻¹ * √(PK.t k)) = fun _ => (1 : ℝ) from
        funext fun k => inv_mul_cancel₀ (sqrt_pos.mpr (hPK_pos k)).ne']
      exact trial_mat_one PK
    have hDinv_sq : D⁻¹ * D⁻¹ = Kinv := by
      have hKKinv : K * Kinv = 1 := by
        calc K * Kinv = Emhalf * W * (Emhalf * Ehalf) * Winv * Ehalf := by
              simp only [K, Kinv, Matrix.mul_assoc]
          _ = Emhalf * (W * Winv) * Ehalf := by rw [hE_inv2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Emhalf * Ehalf := by rw [hW_inv1, Matrix.mul_one]
          _ = 1 := hE_inv2
      have hDinvK : (D⁻¹ * D⁻¹) * K = 1 := by
        calc D⁻¹ * D⁻¹ * K = D⁻¹ * D⁻¹ * (D * D) := by rw [hD_sq]
          _ = D⁻¹ * (D⁻¹ * D) * D := by simp only [Matrix.mul_assoc]
          _ = D⁻¹ * 1 * D := congrArg (fun A => D⁻¹ * A * D) hDinvD
          _ = D⁻¹ * D := by rw [Matrix.mul_one]
          _ = 1 := hDinvD
      calc D⁻¹ * D⁻¹ = (D⁻¹ * D⁻¹) * (K * Kinv) := by rw [hKKinv, Matrix.mul_one]
        _ = ((D⁻¹ * D⁻¹) * K) * Kinv := by simp only [Matrix.mul_assoc]
        _ = Kinv := by rw [hDinvK, Matrix.one_mul]
    have hbd1 := lyap_perm_bound (packet X i) Pi hi hPi he hD_pd
    dsimp only at hbd1
    rw [hD_sq] at hbd1
    have hK'E : (Pi.U.valᴴ * K * Pi.U.val) * diagReal e * (Pi.U.valᴴ * K * Pi.U.val) =
        Pi.U.valᴴ * F * Pi.U.val := by
      calc (Pi.U.valᴴ * K * Pi.U.val) * diagReal e * (Pi.U.valᴴ * K * Pi.U.val) =
            Pi.U.valᴴ * (K * E * K) * Pi.U.val := by
              simp only [E, Trial.mat, Matrix.mul_assoc]
        _ = Pi.U.valᴴ * F * Pi.U.val := by rw [hKEK]
    rw [hK'E] at hbd1
    have hF_diag_nn (k : Fin d) : 0 ≤ ((Pi.U.valᴴ * F * Pi.U.val) k k).re := by
      rw [conj_diag_quad Pi F k]; exact quad_nn hF_pd.posSemidef _
    have hpi_le : (1 / 4 : ℝ) * ∑ k, (Pi.t k / e k) * ((Pi.U.valᴴ * F * Pi.U.val) k k).re ≤
        (E * F).trace.re := by
      have htrEF : (E * F).trace.re = ∑ k, e k * ((Pi.U.valᴴ * F * Pi.U.val) k k).re := by
        have h1 : (E * F).trace = (diagReal e * (Pi.U.valᴴ * F * Pi.U.val)).trace := by
          simp only [E, Trial.mat, Matrix.mul_assoc]
          rw [trace_mul_comm Pi.U.val]; simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [diag_apply, diagReal, diagonal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [htrEF, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hfrac : (1 / 4 : ℝ) * (Pi.t k / e k) ≤ e k := by
        rw [mul_div_assoc', div_le_iff₀ (he k)]
        have hsq : Pi.t k / 4 = √(Pi.t k / 4) ^ 2 := (sq_sqrt (div_nonneg (Pi.nn k) (by norm_num))).symm
        have h1 : √(Pi.t k / 4) ≤ e k := by dsimp only [e]; linarith
        have h2 : √(Pi.t k / 4) ^ 2 ≤ e k ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfrac (hF_diag_nn k)
    have hX_le : ((packet X i)ᴴ * D * packet X i).permanent.re ≤
        packetP (Xᴴ * X) i * (E * F).trace.re :=
      hbd1.trans (mul_le_mul_of_nonneg_left hpi_le hi.le)
    have hbd2 := lyap_perm_bound (packet X j) Pj hj hPj hf hD_pd.inv
    dsimp only at hbd2
    rw [hDinv_sq] at hbd2
    have hKinv'F : (Pj.U.valᴴ * Kinv * Pj.U.val) * diagReal f * (Pj.U.valᴴ * Kinv * Pj.U.val) =
        Pj.U.valᴴ * E * Pj.U.val := by
      calc (Pj.U.valᴴ * Kinv * Pj.U.val) * diagReal f * (Pj.U.valᴴ * Kinv * Pj.U.val) =
            Pj.U.valᴴ * (Kinv * F * Kinv) * Pj.U.val := by
              simp only [F, Trial.mat, Matrix.mul_assoc]
        _ = Pj.U.valᴴ * E * Pj.U.val := by rw [hKinvFKinv]
    rw [hKinv'F] at hbd2
    have hE_pd : E.PosDef := Marginal.metric_positive Pi.U.property.2 he
    have hE_diag_nn (l : Fin d) : 0 ≤ ((Pj.U.valᴴ * E * Pj.U.val) l l).re := by
      rw [conj_diag_quad Pj E l]; exact quad_nn hE_pd.posSemidef _
    have hpj_le : (1 / 4 : ℝ) * ∑ l, (Pj.t l / f l) * ((Pj.U.valᴴ * E * Pj.U.val) l l).re ≤
        (E * F).trace.re := by
      have htrFE : (E * F).trace.re = ∑ l, f l * ((Pj.U.valᴴ * E * Pj.U.val) l l).re := by
        rw [trace_mul_comm E F]
        have h1 : (F * E).trace = (diagReal f * (Pj.U.valᴴ * E * Pj.U.val)).trace := by
          simp only [F, Trial.mat, Matrix.mul_assoc]
          rw [trace_mul_comm Pj.U.val]; simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [diag_apply, diagReal, diagonal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [htrFE, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have hfrac : (1 / 4 : ℝ) * (Pj.t l / f l) ≤ f l := by
        rw [mul_div_assoc', div_le_iff₀ (hf l)]
        have hsq : Pj.t l / 4 = √(Pj.t l / 4) ^ 2 := (sq_sqrt (div_nonneg (Pj.nn l) (by norm_num))).symm
        have h1 : √(Pj.t l / 4) ≤ f l := by dsimp only [f]; linarith
        have h2 : √(Pj.t l / 4) ^ 2 ≤ f l ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h1 2
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfrac (hE_diag_nn l)
    have hY_le : ((packet X j)ᴴ * D⁻¹ * packet X j).permanent.re ≤
        packetP (Xᴴ * X) j * (E * F).trace.re :=
      hbd2.trans (mul_le_mul_of_nonneg_left hpj_le hj.le)
    have htrEF_nn : 0 ≤ (E * F).trace.re := by
      rw [trace_mat_mul]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (overlap_nn _ _ _ _) (he k).le) (hf l).le
    have hrec : reciprocal X i j ≤ √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) * (E * F).trace.re := by
      have htr := reciprocal_le_trial X i j ⟨D, hD_pd⟩
      rw [metricTrial] at htr
      have hpx_nn : 0 ≤ ((packet X i)ᴴ * D * packet X i).permanent.re :=
        (Complex.nonneg_iff.mp (permanent_nonneg (hD_pd.posSemidef.conjTranspose_mul_mul_same _))).1
      have hpy_nn : 0 ≤ ((packet X j)ᴴ * D⁻¹ * packet X j).permanent.re :=
        (Complex.nonneg_iff.mp (permanent_nonneg (hD_pd.inv.posSemidef.conjTranspose_mul_mul_same _))).1
      have hprod := mul_le_mul hX_le hY_le hpy_nn (mul_nonneg hi.le htrEF_nn)
      have hsq : packetP (Xᴴ * X) i * (E * F).trace.re * (packetP (Xᴴ * X) j * (E * F).trace.re) =
          (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) * (E * F).trace.re ^ 2 := by ring
      rw [hsq] at hprod
      refine htr.trans ((sqrt_le_sqrt hprod).trans_eq ?_)
      rw [sqrt_mul (mul_nonneg hi.le hj.le), sqrt_sq htrEF_nn]
    have hdiv : 4 * reciprocal X i j / √(packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) ≤
        4 * (E * F).trace.re := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_iff₀ (sqrt_pos.mpr (mul_pos hi hj))]
      linarith
    have hexpand : 4 * (E * F).trace.re ≤
        (∑ k, ∑ l, overlap Pi Pj k l * √(Pi.t k * Pj.t l)) +
        ε * (4 * (∑ k, √(Pi.t k / 4) + ∑ l, √(Pj.t l / 4) + d)) := by
      rw [trace_mat_mul, Finset.mul_sum]
      have hterm (k l : Fin d) :
          4 * (overlap Pi Pj k l * e k * f l) =
          overlap Pi Pj k l * √(Pi.t k * Pj.t l) +
          4 * δ * (overlap Pi Pj k l * √(Pi.t k / 4) + overlap Pi Pj k l * √(Pj.t l / 4)) +
          4 * δ ^ 2 * overlap Pi Pj k l := by
        dsimp only [e, f]
        have hsqrt : 4 * (√(Pi.t k / 4) * √(Pj.t l / 4)) = √(Pi.t k * Pj.t l) := by
          rw [← sqrt_mul (div_nonneg (Pi.nn k) (by norm_num)),
            show Pi.t k / 4 * (Pj.t l / 4) = (Pi.t k * Pj.t l) / 16 by ring,
            sqrt_div (mul_nonneg (Pi.nn k) (Pj.nn l)),
            show √(16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
          ring
        linear_combination overlap Pi Pj k l * hsqrt
      simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib]
      have s1 : ∑ k, ∑ l, 4 * δ * (overlap Pi Pj k l * √(Pi.t k / 4) +
          overlap Pi Pj k l * √(Pj.t l / 4)) =
          4 * δ * (∑ k, √(Pi.t k / 4) + ∑ l, √(Pj.t l / 4)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul, overlap_row_sum, one_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_mul, overlap_col_sum, one_mul]
      have s2 : ∑ k, ∑ l, 4 * δ ^ 2 * overlap Pi Pj k l = 4 * δ ^ 2 * d := by
        have hr (k : Fin d) : ∑ l, 4 * δ ^ 2 * overlap Pi Pj k l = 4 * δ ^ 2 := by
          rw [← Finset.mul_sum, overlap_row_sum, mul_one]
        simp_rw [hr]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [s1, s2]
      have hδsq : δ ^ 2 ≤ δ := by nlinarith
      have hnn1 : 0 ≤ ∑ k, √(Pi.t k / 4) := Finset.sum_nonneg fun _ _ => sqrt_nonneg _
      have hnn2 : 0 ≤ ∑ l, √(Pj.t l / 4) := Finset.sum_nonneg fun _ _ => sqrt_nonneg _
      have hnn3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
    exact hdiv.trans hexpand
  exact Marginal.remove_error hstep

end Low
end Lieb
