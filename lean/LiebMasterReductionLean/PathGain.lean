module

public import LiebMasterReductionLean.RegularOrbit

/-!
# Gains along paths of five and seven letters

For three consecutive vertices, use the determinant when the two edge
lengths have large product, and complete the square in the third edge
otherwise. A further pair doubles the gain and contributes its own exchange.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction.Path

theorem triple {A : Square 3} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    1 + 3/2 * (‖A 0 1‖ * ‖A 1 2‖) ≤ A.permanent.re := by
  have hd := (Complex.nonneg_iff.mp hp.det_nonneg).1
  rw [Three.cycle_det hp hu,Complex.star_def,Complex.add_conj,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,Complex.ofReal_re] at hd
  rw [Three.cycle_perm hp hu,Complex.star_def,Complex.add_conj,Complex.add_re,Complex.add_re,
    Complex.one_re,Complex.ofReal_re,Complex.ofReal_re]
  have hl := Complex.abs_re_le_norm (A 0 1 * A 1 2 * A 2 0)
  rw [norm_mul,norm_mul] at hl
  have h := sq_nonneg (‖A 0 1‖ - ‖A 1 2‖)
  rcases le_total (‖A 0 1‖ * ‖A 1 2‖) (1/2) with he | he
  · linarith only [(abs_le.mp hl).1,h,sq_nonneg (‖A 2 0‖ - ‖A 0 1‖ * ‖A 1 2‖),
      mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg (A 0 1)) (norm_nonneg (A 1 2)))]
  · linarith only [hd,h,he,sq_nonneg ‖A 2 0‖]

theorem unit_edge {n : ℕ} {A : Square n} (hp : A.PosSemidef)
    (hu : ∀ i, A i i = 1) (i j : Fin n) : ‖A i j‖ ≤ 1 := by
  have he := psd_edge hp i j
  rw [hu,hu,Complex.one_re,one_mul] at he
  nlinarith

theorem extend_pair {n : ℕ} {A : Square (n+2)} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    {w c : ℝ} (hn : 0 ≤ w) (hw : w ≤ 1) (hc : 0 ≤ c)
    (hl : 1 + c * w ≤ (A.submatrix (Fin.castAdd 2) (Fin.castAdd 2)).permanent.re) :
    1 + (1+2*c) * (w * ‖A (Fin.natAdd n 0) (Fin.natAdd n 1)‖^2) ≤ A.permanent.re := by
  let u : Fin n ⊕ Fin 2 ≃ Fin (n+2) := finSumFinEquiv
  let B := A.submatrix (Fin.castAdd 2) (Fin.castAdd 2)
  let C : Square 2 := A.submatrix (Fin.natAdd n) (Fin.natAdd n)
  have hb : B.PosSemidef := hp.submatrix _
  have hd : C.PosSemidef := hp.submatrix _
  have ht := cut_sum (hp.submatrix u)
  rw [perm_reindex] at ht
  change B.permanent * C.permanent ≤ A.permanent at ht
  have h := (Complex.le_def.mp ht).1
  rw [Complex.mul_re,← (Complex.nonneg_iff.mp (permanent_nonneg hb)).2,zero_mul,sub_zero] at h
  have he : C.permanent.re = 1 + ‖C 0 1‖^2 := by
    rw [← two_modulus_diag hd,Complex.ofReal_re,perm_two]
    change ‖C 0 0‖ * ‖C 1 1‖ + ‖C 0 1‖ * ‖C 1 0‖ = _
    have hx (j : Fin 2) : C j j = 1 := hu _
    rw [hx,hx,norm_one,one_mul,← hd.isHermitian.apply 1 0,norm_star,sq]
  rw [he] at h
  have hx : ‖C 0 1‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (unit_edge hp hu _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1 + ‖C 0 1‖^2)).trans h)
  change 1 + (1+2*c) * (w * ‖C 0 1‖^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hc hn),
    mul_le_mul_of_nonneg_right hw (sq_nonneg ‖C 0 1‖)]

private theorem product_unit {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hc : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hc

theorem five {A : Square 5} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    1 + 4 * (‖A 0 1‖ * ‖A 1 2‖ * ‖A 3 4‖^2) ≤ A.permanent.re := by
  have ht := extend_pair (n := 3) hp hu (w := ‖A 0 1‖ * ‖A 1 2‖) (by positivity)
    (product_unit (unit_edge hp hu _ _) (norm_nonneg _) (unit_edge hp hu _ _))
    (c := 3/2) (by norm_num) (triple (hp.submatrix (Fin.castAdd 2)) (fun i => hu _))
  rw [show (1:ℝ)+2*(3/2) = 4 by norm_num] at ht
  exact ht

theorem seven {A : Square 7} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    1 + 9 * (‖A 0 1‖ * ‖A 1 2‖ * ‖A 3 4‖^2 * ‖A 5 6‖^2) ≤ A.permanent.re := by
  have ht := extend_pair (n := 5) hp hu (w := ‖A 0 1‖ * ‖A 1 2‖ * ‖A 3 4‖^2) (by positivity)
    (product_unit (product_unit (unit_edge hp hu _ _) (norm_nonneg _) (unit_edge hp hu _ _))
      (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (unit_edge hp hu _ _)))
    (c := 4) (by norm_num) (five (hp.submatrix (Fin.castAdd 2)) (fun i => hu _))
  rw [show (1:ℝ)+2*4 = 9 by norm_num] at ht
  exact ht

end Lieb.Reduction.Path
