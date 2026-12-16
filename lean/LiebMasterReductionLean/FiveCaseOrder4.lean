module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.Topology.Order.Basic
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb
public import LiebMasterReductionLean.FiveCaseBlockBounds
public import LiebMasterReductionLean.FiveCaseOrder3
public import LiebMasterReductionLean.FiveCaseCertA4

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! ### Complete Proof of Lieb's General Subgroup Conjecture for Order `n = 4`

Covers ALL subgroups `H ≤ S_4` (11 conjugacy classes, 37 irreps), including:
- All 5 ordinary `S_4` immanants (`[4], [1⁴], [3,1], [2,1,1], [2,2]`)
- `D_4, C_4, V_4` via exact `(2, 2)` crossing & exterior-square Cauchy-Schwarz
- `(A_4, ω_3)` via our pure-`ℤ` facially-reduced Gram-cone SOS certificate (`CertA4`) + continuity perturbation
- All intransitive subgroups via `Order3` (`(3,1)` split) or `lieb_block_2_2` (`(2,2)` split)
- Also exports `per4_lower_bound` (`-6 + 4 S2_4 + 2 M2_4 ≤ per_4`) used in Order 5!
-/

/-! #### 1. `4 × 4` Cycle-Type Quantities and Universal Class-Function Expansion -/

def S2_4 (B : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  yEntry B 0 1 + yEntry B 0 2 + yEntry B 0 3 + yEntry B 1 2 + yEntry B 1 3 + yEntry B 2 3

def M2_4 (B : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 2 * yEntry B 1 3 + yEntry B 0 3 * yEntry B 1 2

def T3_4 (B : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  T3 (B.submatrix ![0, 1, 2] ![0, 1, 2]) +
  T3 (B.submatrix ![0, 1, 3] ![0, 1, 3]) +
  T3 (B.submatrix ![0, 2, 3] ![0, 2, 3]) +
  T3 (B.submatrix ![1, 2, 3] ![1, 2, 3])

def T4_4 (B : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  2 * ((B 0 1 * B 1 2 * B 2 3 * B 3 0).re +
       (B 0 1 * B 1 3 * B 3 2 * B 2 0).re +
       (B 0 2 * B 2 1 * B 1 3 * B 3 0).re)

def mkP4 (a b c d : Fin 4) : Equiv.Perm (Fin 4) :=
  let v : Fin 4 → Fin 4 := ![a, b, c, d]
  let inv : Fin 4 → Fin 4 := fun y => ((List.finRange 4).find? (fun x => decide (v x = y))).getD 0
  if h : (∀ x : Fin 4, inv (v x) = x) ∧ (∀ y : Fin 4, v (inv y) = y) then
    ⟨v, inv, h.1, h.2⟩
  else 1

private def L_S4_all : List (Equiv.Perm (Fin 4)) :=
  [ -- (1^4): 1
    mkP4 0 1 2 3,
    -- (2,1^2): 6
    mkP4 1 0 2 3, mkP4 2 1 0 3, mkP4 3 1 2 0, mkP4 0 2 1 3, mkP4 0 3 2 1, mkP4 0 1 3 2,
    -- (2,2): 3
    mkP4 1 0 3 2, mkP4 2 3 0 1, mkP4 3 2 1 0,
    -- (3,1): 8
    mkP4 1 2 0 3, mkP4 2 0 1 3, mkP4 1 3 2 0, mkP4 3 0 2 1,
    mkP4 2 1 3 0, mkP4 3 1 0 2, mkP4 0 2 3 1, mkP4 0 3 1 2,
    -- (4): 6
    mkP4 1 2 3 0, mkP4 3 0 1 2, mkP4 1 3 0 2, mkP4 2 0 3 1, mkP4 2 3 1 0, mkP4 3 2 0 1 ]

private lemma L_S4_all_univ : (Finset.univ : Finset (Equiv.Perm (Fin 4))) = L_S4_all.toFinset := by decide
private lemma L_S4_all_nodup : L_S4_all.Nodup := by decide

/-- Cycle-type classifier for `Equiv.Perm (Fin 4)`: `0 = (1^4)`, `1 = (2)`, `2 = (2,2)`, `3 = (3)`, `4 = (4)`. -/
def ctype4 (σ : Equiv.Perm (Fin 4)) : Fin 5 :=
  let fix := (Finset.univ.filter (fun x : Fin 4 => σ x = x)).card
  if fix = 4 then 0
  else if fix = 2 then 1
  else if fix = 1 then 3
  else if σ * σ = 1 then 2
  else 4

/-- Universal `S_4` real class-function expansion on a correlation matrix `B`. -/
lemma sum_S4_class_corr {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) (w : Fin 5 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 4), ((w (ctype4 σ) : ℝ) : ℂ) * ∏ i : Fin 4, B i (σ i)).re =
      w 0 + w 1 * S2_4 B + w 2 * M2_4 B + w 3 * T3_4 B + w 4 * T4_4 B := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hpair : ∀ i j, B i j * B j i = ((yEntry B i j : ℝ) : ℂ) := fun i j => by
    rw [hHerm i j, Complex.mul_conj]; rfl
  have hre_mul : ∀ (r : ℝ) (z : ℂ), (((r : ℝ) : ℂ) * z).re = r * z.re := fun r z => by
    simp [Complex.mul_re]
  have hconj3 : ∀ a b c : Fin 4,
      (B a c * B b a * B c b).re = (B a b * B b c * B c a).re := fun a b c => by
    have h : B a c * B b a * B c b = starRingEnd ℂ (B a b * B b c * B c a) := by
      simp only [map_mul, ← hHerm]; ring
    rw [h, Complex.conj_re]
  have hconj4 : ∀ a b c d : Fin 4,
      (B a d * B d c * B c b * B b a).re = (B a b * B b c * B c d * B d a).re := fun a b c d => by
    have h : B a d * B d c * B c b * B b a = starRingEnd ℂ (B a b * B b c * B c d * B d a) := by
      simp only [map_mul, ← hHerm]; ring
    rw [h, Complex.conj_re]
  rw [L_S4_all_univ, List.sum_toFinset _ L_S4_all_nodup]
  simp only [L_S4_all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Complex.add_re, Complex.zero_re, hre_mul, Fin.prod_univ_four]
  -- Evaluate `ctype4` and the permutation action on each of the 24 concrete elements via `decide`!
  have hct :
      ctype4 (mkP4 0 1 2 3) = 0 ∧
      ctype4 (mkP4 1 0 2 3) = 1 ∧ ctype4 (mkP4 2 1 0 3) = 1 ∧ ctype4 (mkP4 3 1 2 0) = 1 ∧
      ctype4 (mkP4 0 2 1 3) = 1 ∧ ctype4 (mkP4 0 3 2 1) = 1 ∧ ctype4 (mkP4 0 1 3 2) = 1 ∧
      ctype4 (mkP4 1 0 3 2) = 2 ∧ ctype4 (mkP4 2 3 0 1) = 2 ∧ ctype4 (mkP4 3 2 1 0) = 2 ∧
      ctype4 (mkP4 1 2 0 3) = 3 ∧ ctype4 (mkP4 2 0 1 3) = 3 ∧ ctype4 (mkP4 1 3 2 0) = 3 ∧
      ctype4 (mkP4 3 0 2 1) = 3 ∧ ctype4 (mkP4 2 1 3 0) = 3 ∧ ctype4 (mkP4 3 1 0 2) = 3 ∧
      ctype4 (mkP4 0 2 3 1) = 3 ∧ ctype4 (mkP4 0 3 1 2) = 3 ∧
      ctype4 (mkP4 1 2 3 0) = 4 ∧ ctype4 (mkP4 3 0 1 2) = 4 ∧ ctype4 (mkP4 1 3 0 2) = 4 ∧
      ctype4 (mkP4 2 0 3 1) = 4 ∧ ctype4 (mkP4 2 3 1 0) = 4 ∧ ctype4 (mkP4 3 2 0 1) = 4 := by decide
  have hv : ∀ a b c d : Fin 4, Function.Bijective ![a, b, c, d] →
      mkP4 a b c d 0 = a ∧ mkP4 a b c d 1 = b ∧ mkP4 a b c d 2 = c ∧ mkP4 a b c d 3 = d := by
    decide
  simp only [hct,
    (hv 0 1 2 3 (by decide)).1, (hv 0 1 2 3 (by decide)).2.1, (hv 0 1 2 3 (by decide)).2.2.1, (hv 0 1 2 3 (by decide)).2.2.2,
    (hv 1 0 2 3 (by decide)).1, (hv 1 0 2 3 (by decide)).2.1, (hv 1 0 2 3 (by decide)).2.2.1, (hv 1 0 2 3 (by decide)).2.2.2,
    (hv 2 1 0 3 (by decide)).1, (hv 2 1 0 3 (by decide)).2.1, (hv 2 1 0 3 (by decide)).2.2.1, (hv 2 1 0 3 (by decide)).2.2.2,
    (hv 3 1 2 0 (by decide)).1, (hv 3 1 2 0 (by decide)).2.1, (hv 3 1 2 0 (by decide)).2.2.1, (hv 3 1 2 0 (by decide)).2.2.2,
    (hv 0 2 1 3 (by decide)).1, (hv 0 2 1 3 (by decide)).2.1, (hv 0 2 1 3 (by decide)).2.2.1, (hv 0 2 1 3 (by decide)).2.2.2,
    (hv 0 3 2 1 (by decide)).1, (hv 0 3 2 1 (by decide)).2.1, (hv 0 3 2 1 (by decide)).2.2.1, (hv 0 3 2 1 (by decide)).2.2.2,
    (hv 0 1 3 2 (by decide)).1, (hv 0 1 3 2 (by decide)).2.1, (hv 0 1 3 2 (by decide)).2.2.1, (hv 0 1 3 2 (by decide)).2.2.2,
    (hv 1 0 3 2 (by decide)).1, (hv 1 0 3 2 (by decide)).2.1, (hv 1 0 3 2 (by decide)).2.2.1, (hv 1 0 3 2 (by decide)).2.2.2,
    (hv 2 3 0 1 (by decide)).1, (hv 2 3 0 1 (by decide)).2.1, (hv 2 3 0 1 (by decide)).2.2.1, (hv 2 3 0 1 (by decide)).2.2.2,
    (hv 3 2 1 0 (by decide)).1, (hv 3 2 1 0 (by decide)).2.1, (hv 3 2 1 0 (by decide)).2.2.1, (hv 3 2 1 0 (by decide)).2.2.2,
    (hv 1 2 0 3 (by decide)).1, (hv 1 2 0 3 (by decide)).2.1, (hv 1 2 0 3 (by decide)).2.2.1, (hv 1 2 0 3 (by decide)).2.2.2,
    (hv 2 0 1 3 (by decide)).1, (hv 2 0 1 3 (by decide)).2.1, (hv 2 0 1 3 (by decide)).2.2.1, (hv 2 0 1 3 (by decide)).2.2.2,
    (hv 1 3 2 0 (by decide)).1, (hv 1 3 2 0 (by decide)).2.1, (hv 1 3 2 0 (by decide)).2.2.1, (hv 1 3 2 0 (by decide)).2.2.2,
    (hv 3 0 2 1 (by decide)).1, (hv 3 0 2 1 (by decide)).2.1, (hv 3 0 2 1 (by decide)).2.2.1, (hv 3 0 2 1 (by decide)).2.2.2,
    (hv 2 1 3 0 (by decide)).1, (hv 2 1 3 0 (by decide)).2.1, (hv 2 1 3 0 (by decide)).2.2.1, (hv 2 1 3 0 (by decide)).2.2.2,
    (hv 3 1 0 2 (by decide)).1, (hv 3 1 0 2 (by decide)).2.1, (hv 3 1 0 2 (by decide)).2.2.1, (hv 3 1 0 2 (by decide)).2.2.2,
    (hv 0 2 3 1 (by decide)).1, (hv 0 2 3 1 (by decide)).2.1, (hv 0 2 3 1 (by decide)).2.2.1, (hv 0 2 3 1 (by decide)).2.2.2,
    (hv 0 3 1 2 (by decide)).1, (hv 0 3 1 2 (by decide)).2.1, (hv 0 3 1 2 (by decide)).2.2.1, (hv 0 3 1 2 (by decide)).2.2.2,
    (hv 1 2 3 0 (by decide)).1, (hv 1 2 3 0 (by decide)).2.1, (hv 1 2 3 0 (by decide)).2.2.1, (hv 1 2 3 0 (by decide)).2.2.2,
    (hv 3 0 1 2 (by decide)).1, (hv 3 0 1 2 (by decide)).2.1, (hv 3 0 1 2 (by decide)).2.2.1, (hv 3 0 1 2 (by decide)).2.2.2,
    (hv 1 3 0 2 (by decide)).1, (hv 1 3 0 2 (by decide)).2.1, (hv 1 3 0 2 (by decide)).2.2.1, (hv 1 3 0 2 (by decide)).2.2.2,
    (hv 2 0 3 1 (by decide)).1, (hv 2 0 3 1 (by decide)).2.1, (hv 2 0 3 1 (by decide)).2.2.1, (hv 2 0 3 1 (by decide)).2.2.2,
    (hv 2 3 1 0 (by decide)).1, (hv 2 3 1 0 (by decide)).2.1, (hv 2 3 1 0 (by decide)).2.2.1, (hv 2 3 1 0 (by decide)).2.2.2,
    (hv 3 2 0 1 (by decide)).1, (hv 3 2 0 1 (by decide)).2.1, (hv 3 2 0 1 (by decide)).2.2.1, (hv 3 2 0 1 (by decide)).2.2.2,
    hdiag, one_mul, mul_one]
  -- Simplify each transposition, double transposition, 3-cycle pair, and 4-cycle pair!
  have e01 : (B 0 1 * B 1 0).re = yEntry B 0 1 := by rw [hpair, Complex.ofReal_re]
  have e02 : (B 0 2 * B 2 0).re = yEntry B 0 2 := by rw [hpair, Complex.ofReal_re]
  have e03 : (B 0 3 * B 3 0).re = yEntry B 0 3 := by rw [hpair, Complex.ofReal_re]
  have e12 : (B 1 2 * B 2 1).re = yEntry B 1 2 := by rw [hpair, Complex.ofReal_re]
  have e13 : (B 1 3 * B 3 1).re = yEntry B 1 3 := by rw [hpair, Complex.ofReal_re]
  have e23 : (B 2 3 * B 3 2).re = yEntry B 2 3 := by rw [hpair, Complex.ofReal_re]
  have m0123 : (B 0 1 * B 1 0 * B 2 3 * B 3 2).re = yEntry B 0 1 * yEntry B 2 3 := by
    rw [show B 0 1 * B 1 0 * B 2 3 * B 3 2 = (B 0 1 * B 1 0) * (B 2 3 * B 3 2) by ring,
      hpair, hpair, ← Complex.ofReal_mul, Complex.ofReal_re]
  have m0213 : (B 0 2 * B 1 3 * B 2 0 * B 3 1).re = yEntry B 0 2 * yEntry B 1 3 := by
    rw [show B 0 2 * B 1 3 * B 2 0 * B 3 1 = (B 0 2 * B 2 0) * (B 1 3 * B 3 1) by ring,
      hpair, hpair, ← Complex.ofReal_mul, Complex.ofReal_re]
  have m0312 : (B 0 3 * B 1 2 * B 2 1 * B 3 0).re = yEntry B 0 3 * yEntry B 1 2 := by
    rw [show B 0 3 * B 1 2 * B 2 1 * B 3 0 = (B 0 3 * B 3 0) * (B 1 2 * B 2 1) by ring,
      hpair, hpair, ← Complex.ofReal_mul, Complex.ofReal_re]
  have c3_012 : (B 0 2 * B 1 0 * B 2 1).re = (B 0 1 * B 1 2 * B 2 0).re := hconj3 0 1 2
  have c3_013 : (B 0 3 * B 1 0 * B 3 1).re = (B 0 1 * B 1 3 * B 3 0).re := hconj3 0 1 3
  have c3_023 : (B 0 3 * B 2 0 * B 3 2).re = (B 0 2 * B 2 3 * B 3 0).re := hconj3 0 2 3
  have c3_123 : (B 1 3 * B 2 1 * B 3 2).re = (B 1 2 * B 2 3 * B 3 1).re := hconj3 1 2 3
  have c4_1 : (B 0 3 * B 1 0 * B 2 1 * B 3 2).re = (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by
    have := hconj4 0 1 2 3; rwa [show B 0 3 * B 3 2 * B 2 1 * B 1 0 = B 0 3 * B 1 0 * B 2 1 * B 3 2 by ring] at this
  have c4_2 : (B 0 2 * B 1 0 * B 2 3 * B 3 1).re = (B 0 1 * B 1 3 * B 3 2 * B 2 0).re := by
    have := hconj4 0 1 3 2; rwa [show B 0 2 * B 2 3 * B 3 1 * B 1 0 = B 0 2 * B 1 0 * B 2 3 * B 3 1 by ring] at this
  have c4_3 : (B 0 3 * B 1 2 * B 2 0 * B 3 1).re = (B 0 2 * B 2 1 * B 1 3 * B 3 0).re := by
    have := hconj4 0 2 1 3; rwa [show B 0 3 * B 3 1 * B 1 2 * B 2 0 = B 0 3 * B 1 2 * B 2 0 * B 3 1 by ring] at this
  have c4_2a : (B 0 1 * B 1 3 * B 2 0 * B 3 2).re = (B 0 1 * B 1 3 * B 3 2 * B 2 0).re := by
    congr 1; ring
  have c4_3a : (B 0 2 * B 1 3 * B 2 1 * B 3 0).re = (B 0 2 * B 2 1 * B 1 3 * B 3 0).re := by
    congr 1; ring
  simp only [Complex.one_re, e01, e02, e03, e12, e13, e23, m0123, m0213, m0312,
    c3_012, c3_013, c3_023, c3_123, c4_1, c4_2, c4_3, c4_2a, c4_3a,
    S2_4, M2_4, T3_4, T4_4, T3, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma permanent_fin4_corr {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (permanent B).re = 1 + S2_4 B + M2_4 B + T3_4 B + T4_4 B := by
  have h := sum_S4_class_corr hB hdiag (fun _ => 1)
  simpa [permanent] using h

lemma det_fin4_corr {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (B.det).re = 1 - S2_4 B + M2_4 B + T3_4 B - T4_4 B := by
  have hsign : ∀ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ((![1, -1, 1, 1, -1] (ctype4 σ) : ℝ) : ℂ) := by
    intro σ
    have hZ : (Equiv.Perm.sign σ : ℤ) = ![(1 : ℤ), -1, 1, 1, -1] (ctype4 σ) := by revert σ; decide
    rw [hZ]; generalize ctype4 σ = c; fin_cases c <;> norm_num
  have h := sum_S4_class_corr hB hdiag ![1, -1, 1, 1, -1]
  have hdet : B.det = ∑ σ : Equiv.Perm (Fin 4), ((![1, -1, 1, 1, -1] (ctype4 σ) : ℝ) : ℂ) * ∏ i : Fin 4, B i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul, hsign σ]
    rfl
  rw [hdet, h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! #### 2. Explicit `S_4` Matrix Representations, `per4_lower_bound`, and All 5 Ordinary `S_4` Immanants -/

def stdMat4Z (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (if σ j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if σ 3 = i.castSucc then (1 : ℤ) else 0)

private lemma stdMat4Z_one : stdMat4Z 1 = 1 := by decide

private lemma stdMat4Z_mul (σ τ : Equiv.Perm (Fin 4)) : stdMat4Z (σ * τ) = stdMat4Z σ * stdMat4Z τ := by
  ext i j
  simp only [stdMat4Z, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  have hsum : ∀ u : Fin 4,
      ∑ k : Fin 3, ((if σ k.castSucc = i.castSucc then (1 : ℤ) else 0) - (if σ 3 = i.castSucc then 1 else 0)) *
        (if u = k.castSucc then (1 : ℤ) else 0) =
      (if σ u = i.castSucc then (1 : ℤ) else 0) - (if σ 3 = i.castSucc then 1 else 0) := by
    intro u
    rw [Fin.sum_univ_three]
    have h0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
    have h1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    have h2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    rw [h0, h1, h2]
    fin_cases u <;> simp
  simp_rw [mul_sub, Finset.sum_sub_distrib, hsum]
  simp only [sub_sub_sub_cancel_right]
  congr 1

private lemma stdMat4Z_trace : ∀ σ : Equiv.Perm (Fin 4),
    (stdMat4Z σ).trace = ![(3 : ℤ), 1, -1, 0, -1] (ctype4 σ) := by decide

/-- Standard 3D irreducible representation `[3, 1]` of `S_4`. -/
def repS4_31 : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun σ := (stdMat4Z σ.1).map (Int.cast : ℤ → ℂ)
  map_one' := by
    ext i j
    have h := congrFun (congrFun stdMat4Z_one i) j
    simp only [Matrix.map_apply, Subgroup.coe_one, h, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' σ τ := by
    ext i j
    have h := congrFun (congrFun (stdMat4Z_mul σ.1 τ.1) i) j
    simp only [Matrix.map_apply, Subgroup.coe_mul, h, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- Alternating-twisted 3D irreducible representation `[2, 1, 1]` of `S_4`. -/
def repS4_211 : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun σ := ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) • repS4_31 σ
  map_one' := by simp [map_one]
  map_mul' σ τ := by
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm]

/-- Quotient map `S_4 →* S_3` via action on the 3 matchings `{{0,1},{2,3}}, {{0,2},{1,3}}, {{0,3},{1,2}}`. -/
def s4ToS3Fun (σ : Equiv.Perm (Fin 4)) : Fin 3 → Fin 3
  | 0 => if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then 0
         else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then 1
         else 2
  | 1 => if (σ 0 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 2 = 3) ∨ (σ 0 = 3 ∧ σ 2 = 2) then 0
         else if (σ 0 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 1 ∧ σ 2 = 3) ∨ (σ 0 = 3 ∧ σ 2 = 1) then 1
         else 2
  | 2 => if (σ 0 = 0 ∧ σ 3 = 1) ∨ (σ 0 = 1 ∧ σ 3 = 0) ∨ (σ 0 = 2 ∧ σ 3 = 3) ∨ (σ 0 = 3 ∧ σ 3 = 2) then 0
         else if (σ 0 = 0 ∧ σ 3 = 2) ∨ (σ 0 = 2 ∧ σ 3 = 0) ∨ (σ 0 = 1 ∧ σ 3 = 3) ∨ (σ 0 = 3 ∧ σ 3 = 1) then 1
         else 2

def mat22Z (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 2) (Fin 2) ℤ :=
  let f := s4ToS3Fun σ
  Matrix.of fun i j =>
    (if f j.castSucc = i.castSucc then (1 : ℤ) else 0) -
    (if f 2 = i.castSucc then (1 : ℤ) else 0)

private lemma mat22Z_one : mat22Z 1 = 1 := by decide

private def pairClass4 (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private lemma s4ToS3Fun_mul (σ τ : Equiv.Perm (Fin 4)) (k : Fin 3) :
    s4ToS3Fun (σ * τ) k = s4ToS3Fun σ (s4ToS3Fun τ k) := by
  have hmem : ∀ p : Equiv.Perm (Fin 4), p ∈ L_S4_all :=
    fun p => List.mem_toFinset.mp (L_S4_all_univ ▸ Finset.mem_univ p)
  have hact_bool : L_S4_all.all (fun p =>
      (List.finRange 4).all (fun a => (List.finRange 4).all (fun b =>
        decide (a = b) || decide (s4ToS3Fun p (pairClass4 a b) = pairClass4 (p a) (p b))))) = true := by decide
  have hact : ∀ p ∈ L_S4_all, ∀ a b : Fin 4, a ≠ b →
      s4ToS3Fun p (pairClass4 a b) = pairClass4 (p a) (p b) := by
    intro p hp a b hab
    have h1 := List.all_eq_true.mp hact_bool p hp
    have h2 := List.all_eq_true.mp h1 a (List.mem_finRange a)
    have h3 := List.all_eq_true.mp h2 b (List.mem_finRange b)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    exact h3.resolve_left hab
  have hdef0 : ∀ p : Equiv.Perm (Fin 4), s4ToS3Fun p 0 = pairClass4 (p 0) (p 1) := fun _ => rfl
  have hdef1 : ∀ p : Equiv.Perm (Fin 4), s4ToS3Fun p 1 = pairClass4 (p 0) (p 2) := fun _ => rfl
  have hdef2 : ∀ p : Equiv.Perm (Fin 4), s4ToS3Fun p 2 = pairClass4 (p 0) (p 3) := fun _ => rfl
  match k with
  | 0 =>
    rw [hdef0 (σ * τ), hdef0 τ]
    exact (hact σ (hmem σ) (τ 0) (τ 1) (fun h => by have := τ.injective h; omega)).symm
  | 1 =>
    rw [hdef1 (σ * τ), hdef1 τ]
    exact (hact σ (hmem σ) (τ 0) (τ 2) (fun h => by have := τ.injective h; omega)).symm
  | 2 =>
    rw [hdef2 (σ * τ), hdef2 τ]
    exact (hact σ (hmem σ) (τ 0) (τ 3) (fun h => by have := τ.injective h; omega)).symm

private lemma mat22Z_mul (σ τ : Equiv.Perm (Fin 4)) : mat22Z (σ * τ) = mat22Z σ * mat22Z τ := by
  ext i j
  simp only [mat22Z, Matrix.mul_apply, Matrix.of_apply, s4ToS3Fun_mul]
  have hsum : ∀ u : Fin 3,
      ∑ k : Fin 2, ((if s4ToS3Fun σ k.castSucc = i.castSucc then (1 : ℤ) else 0) -
          (if s4ToS3Fun σ 2 = i.castSucc then 1 else 0)) *
        (if u = k.castSucc then (1 : ℤ) else 0) =
      (if s4ToS3Fun σ u = i.castSucc then (1 : ℤ) else 0) - (if s4ToS3Fun σ 2 = i.castSucc then 1 else 0) := by
    intro u
    rw [Fin.sum_univ_two]
    have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
    have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
    rw [h0, h1]
    fin_cases u <;> simp
  simp_rw [mul_sub, Finset.sum_sub_distrib, hsum]
  simp only [sub_sub_sub_cancel_right]

private lemma mat22Z_trace : ∀ σ : Equiv.Perm (Fin 4),
    (mat22Z σ).trace = ![(2 : ℤ), 0, 2, -1, 0] (ctype4 σ) := by decide

/-- 2D irreducible representation `[2, 2]` of `S_4`. -/
def repS4_22 : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun σ := (mat22Z σ.1).map (Int.cast : ℤ → ℂ)
  map_one' := by
    ext i j
    have h := congrFun (congrFun mat22Z_one i) j
    simp only [Matrix.map_apply, Subgroup.coe_one, h, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' σ τ := by
    ext i j
    have h := congrFun (congrFun (mat22Z_mul σ.1 τ.1) i) j
    simp only [Matrix.map_apply, Subgroup.coe_mul, h, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

/-- 1D trivial and sign representations of `S_4`. -/
def repS4_4 : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (Matrix.one_mul 1).symm

def repS4_1111 : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun σ := ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  map_one' := by simp
  map_mul' σ τ := by
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    rw [mul_comm]

lemma repChar_S4_31 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) :
    repChar repS4_31 σ = ((![(3 : ℝ), 1, -1, 0, -1] (ctype4 σ.1) : ℝ) : ℂ) := by
  have htr : repChar repS4_31 σ = (((stdMat4Z σ.1).trace : ℤ) : ℂ) := by
    simp [repChar, repS4_31, Matrix.trace]
  rw [htr, stdMat4Z_trace σ.1]
  generalize ctype4 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S4_211 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) :
    repChar repS4_211 σ = ((![(3 : ℝ), -1, -1, 0, 1] (ctype4 σ.1) : ℝ) : ℂ) := by
  have htr : repChar repS4_211 σ = ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) * repChar repS4_31 σ := by
    simp [repChar, repS4_211, Matrix.trace_smul]
  rw [htr, repChar_S4_31]
  have hZ : (Equiv.Perm.sign σ.1 : ℤ) = ![(1 : ℤ), -1, 1, 1, -1] (ctype4 σ.1) := by
    generalize σ.1 = τ; revert τ; decide
  rw [hZ]
  generalize ctype4 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S4_22 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) :
    repChar repS4_22 σ = ((![(2 : ℝ), 0, 2, -1, 0] (ctype4 σ.1) : ℝ) : ℂ) := by
  have htr : repChar repS4_22 σ = (((mat22Z σ.1).trace : ℤ) : ℂ) := by
    simp [repChar, repS4_22, Matrix.trace]
  rw [htr, mat22Z_trace σ.1]
  generalize ctype4 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S4_1111 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) :
    repChar repS4_1111 σ = ((![(1 : ℝ), -1, 1, 1, -1] (ctype4 σ.1) : ℝ) : ℂ) := by
  have htr : repChar repS4_1111 σ = ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) := by
    simp [repChar, repS4_1111, Matrix.trace_smul, Matrix.trace_one]
  rw [htr]
  have hZ : (Equiv.Perm.sign σ.1 : ℤ) = ![(1 : ℤ), -1, 1, 1, -1] (ctype4 σ.1) := by
    generalize σ.1 = τ; revert τ; decide
  rw [hZ]
  generalize ctype4 σ.1 = c; fin_cases c <;> norm_num

lemma immanant_top_eq_sum_S4 (w : Fin 5 → ℝ) (χ : (⊤ : Subgroup (Equiv.Perm (Fin 4))) → ℂ)
    (hχ : ∀ σ, χ σ = ((w (ctype4 σ.1) : ℝ) : ℂ))
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (immanant ⊤ χ B).re = w 0 + w 1 * S2_4 B + w 2 * M2_4 B + w 3 * T3_4 B + w 4 * T4_4 B := by
  unfold immanant
  let e : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≃ Equiv.Perm (Fin 4) :=
    Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _
  have hsum : ∑ σ : (⊤ : Subgroup (Equiv.Perm (Fin 4))), χ σ * ∏ i : Fin 4, B i (σ.1 i) =
      ∑ σ : Equiv.Perm (Fin 4), ((w (ctype4 σ) : ℝ) : ℂ) * ∏ i : Fin 4, B i (σ i) :=
    Fintype.sum_equiv e _ _ (fun σ => by simp [e, hχ σ])
  rw [hsum]
  exact sum_S4_class_corr hB hdiag w

/-- Exact Schur nonnegativity of `d_{[2,1,1]}`: `0 ≤ 3 - S2_4 B - M2_4 B + T4_4 B`. -/
lemma d211_fin4_nonneg {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    0 ≤ 3 - S2_4 B - M2_4 B + T4_4 B := by
  have hnn := (immanant_nonneg_of_rep (⊤ : Subgroup (Equiv.Perm (Fin 4))) repS4_211 hB).2
  have heq := immanant_top_eq_sum_S4 ![3, -1, -1, 0, 1] (repChar repS4_211) repChar_S4_211 hB.isHermitian hdiag
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
  linarith

/-- Exported `4 × 4` permanent lower bound (`Sub4` in Order 5!):
`-6 + 4 * S2_4 B + 2 * M2_4 B ≤ (permanent B).re`!
Exact 2-term identity: `per_4 B - (-6 + 4 S2_4 + 2 M2_4) = d_{[2,1,1]}(B) + ∑_{k=0}^3 det(B[k^c]) ≥ 0`! -/
theorem per4_lower_bound {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    -6 + 4 * S2_4 B + 2 * M2_4 B ≤ (permanent B).re := by
  have h211 := d211_fin4_nonneg hB hdiag
  have hd0 : 0 ≤ ((B.submatrix ![0, 1, 2] ![0, 1, 2]).det).re := (Complex.le_def.mp (hB.submatrix _).det_nonneg).1
  have hd1 : 0 ≤ ((B.submatrix ![0, 1, 3] ![0, 1, 3]).det).re := (Complex.le_def.mp (hB.submatrix _).det_nonneg).1
  have hd2 : 0 ≤ ((B.submatrix ![0, 2, 3] ![0, 2, 3]).det).re := (Complex.le_def.mp (hB.submatrix _).det_nonneg).1
  have hd3 : 0 ≤ ((B.submatrix ![1, 2, 3] ![1, 2, 3]).det).re := (Complex.le_def.mp (hB.submatrix _).det_nonneg).1
  rw [det_fin3_corr (hB.submatrix _).isHermitian (fun i => by fin_cases i <;> simp [hdiag])] at hd0 hd1 hd2 hd3
  have hper := permanent_fin4_corr hB.isHermitian hdiag
  simp only [S3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    yEntry] at hd0 hd1 hd2 hd3
  dsimp only [S2_4, T3_4, yEntry] at hper h211 ⊢
  linarith

/-- `1 + M2_4 B ≤ (permanent B).re` for EVERY `4 × 4` correlation matrix `B`! -/
theorem one_add_M2_le_per4 {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    1 + M2_4 B ≤ (permanent B).re := by
  have hpair : ∀ g : Equiv.Perm (Fin 4),
      (1 + yEntry B (g 0) (g 1)) * (1 + yEntry B (g 2) (g 3)) ≤ (permanent B).re := by
    intro g
    have hBg : (B.submatrix g g).PosSemidef := hB.submatrix g
    have hlb := lieb_block_2_2 hBg
    rw [permanent_submatrix_perm g B] at hlb
    have hp1 := permanent_fin2_herm (hBg.submatrix ![0, 1]).isHermitian
    have hp2 := permanent_fin2_herm (hBg.submatrix ![2, 3]).isHermitian
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, one_mul] at hp1 hp2
    rw [hp1, hp2] at hlb
    have heq1 : yEntry ((B.submatrix g g).submatrix ![0, 1] ![0, 1]) 0 1 = yEntry B (g 0) (g 1) := rfl
    have heq2 : yEntry ((B.submatrix g g).submatrix ![2, 3] ![2, 3]) 0 1 = yEntry B (g 2) (g 3) := rfl
    rw [heq1, heq2] at hlb
    have hre : ((1 + (yEntry B (g 0) (g 1) : ℂ)) * (1 + (yEntry B (g 2) (g 3) : ℂ))).re =
        (1 + yEntry B (g 0) (g 1)) * (1 + yEntry B (g 2) (g 3)) := by
      simp [Complex.mul_re]
    linarith
  have p1 := hpair 1
  have p2 := hpair (mkP4 0 2 1 3)
  have p3 := hpair (mkP4 0 3 1 2)
  have h2v : mkP4 0 2 1 3 0 = 0 ∧ mkP4 0 2 1 3 1 = 2 ∧ mkP4 0 2 1 3 2 = 1 ∧ mkP4 0 2 1 3 3 = 3 := by decide
  have h3v : mkP4 0 3 1 2 0 = 0 ∧ mkP4 0 3 1 2 1 = 3 ∧ mkP4 0 3 1 2 2 = 1 ∧ mkP4 0 3 1 2 3 = 2 := by decide
  simp only [Equiv.Perm.coe_one, id_eq] at p1
  rw [h2v.1, h2v.2.1, h2v.2.2.1, h2v.2.2.2] at p2
  rw [h3v.1, h3v.2.1, h3v.2.2.1, h3v.2.2.2] at p3
  have hle1 : ∀ i j, yEntry B i j ≤ 1 := fun i j => yEntry_le_one hB hdiag i j
  have hnn : ∀ i j, 0 ≤ yEntry B i j := fun i j => yEntry_nonneg B i j
  -- Let `m1 = y01 y23`, `m2 = y02 y13`, `m3 = y03 y12`. For whichever is largest, `1 + 3 m ≤ (1 + y_a)(1 + y_b)`!
  dsimp only [M2_4]
  by_cases h12 : yEntry B 0 2 * yEntry B 1 3 ≤ yEntry B 0 1 * yEntry B 2 3
  · by_cases h13 : yEntry B 0 3 * yEntry B 1 2 ≤ yEntry B 0 1 * yEntry B 2 3
    · have ha : yEntry B 0 1 * yEntry B 2 3 ≤ yEntry B 0 1 := by nlinarith [hnn 0 1, hle1 2 3]
      have hb : yEntry B 0 1 * yEntry B 2 3 ≤ yEntry B 2 3 := by nlinarith [hnn 2 3, hle1 0 1]
      nlinarith
    · have ha : yEntry B 0 3 * yEntry B 1 2 ≤ yEntry B 0 3 := by nlinarith [hnn 0 3, hle1 1 2]
      have hb : yEntry B 0 3 * yEntry B 1 2 ≤ yEntry B 1 2 := by nlinarith [hnn 1 2, hle1 0 3]
      nlinarith
  · by_cases h23 : yEntry B 0 3 * yEntry B 1 2 ≤ yEntry B 0 2 * yEntry B 1 3
    · have ha : yEntry B 0 2 * yEntry B 1 3 ≤ yEntry B 0 2 := by nlinarith [hnn 0 2, hle1 1 3]
      have hb : yEntry B 0 2 * yEntry B 1 3 ≤ yEntry B 1 3 := by nlinarith [hnn 1 3, hle1 0 2]
      nlinarith
    · have ha : yEntry B 0 3 * yEntry B 1 2 ≤ yEntry B 0 3 := by nlinarith [hnn 0 3, hle1 1 2]
      have hb : yEntry B 0 3 * yEntry B 1 2 ≤ yEntry B 1 2 := by nlinarith [hnn 1 2, hle1 0 3]
      nlinarith

lemma one_le_per4 {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) : 1 ≤ (permanent B).re := by
  have h := one_add_M2_le_per4 hB hdiag
  have hM : 0 ≤ M2_4 B := by
    have hy := yEntry_nonneg B; dsimp [M2_4]
    nlinarith [hy 0 1, hy 2 3, hy 0 2, hy 1 3, hy 0 3, hy 1 2]
  linarith

/-- All 5 ordinary `S_4` immanant bounds on correlation matrices `B ∈ H_4^+`. -/
theorem S4_five_immanants_le_per4 {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant ⊤ (repChar repS4_4) B).re ≤ 1 * (permanent B).re ∧
    (immanant ⊤ (repChar repS4_1111) B).re ≤ 1 * (permanent B).re ∧
    (immanant ⊤ (repChar repS4_31) B).re ≤ 3 * (permanent B).re ∧
    (immanant ⊤ (repChar repS4_211) B).re ≤ 3 * (permanent B).re ∧
    (immanant ⊤ (repChar repS4_22) B).re ≤ 2 * (permanent B).re := by
  have hper := permanent_fin4_corr hB.isHermitian hdiag
  have hdet := det_fin4_corr hB.isHermitian hdiag
  have h1 : (immanant ⊤ (repChar repS4_4) B).re ≤ 1 * (permanent B).re := by
    have heq := immanant_top_eq_sum_S4 ![1, 1, 1, 1, 1] (repChar repS4_4)
      (fun σ => by simp [repChar, repS4_4, Matrix.trace_one]; generalize ctype4 σ.1 = c; fin_cases c <;> simp)
      hB.isHermitian hdiag
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    linarith
  have h2 : (immanant ⊤ (repChar repS4_1111) B).re ≤ 1 * (permanent B).re := by
    have heq := immanant_top_eq_sum_S4 ![1, -1, 1, 1, -1] (repChar repS4_1111) repChar_S4_1111 hB.isHermitian hdiag
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    have hhad := hadamard_corr hB hdiag
    have hge1 := one_le_per4 hB hdiag
    linarith
  have h3 : (immanant ⊤ (repChar repS4_31) B).re ≤ 3 * (permanent B).re := by
    have heq := immanant_top_eq_sum_S4 ![3, 1, -1, 0, -1] (repChar repS4_31) repChar_S4_31 hB.isHermitian hdiag
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    have hl0 := lieb_split_one_any hB 0
    have hl1 := lieb_split_one_any hB 1
    have hl2 := lieb_split_one_any hB 2
    have hl3 := lieb_split_one_any hB 3
    simp only [hdiag, one_mul] at hl0 hl1 hl2 hl3
    rw [permanent_fin3_corr (hB.submatrix _).isHermitian (fun i => by simp [hdiag])] at hl0 hl1 hl2 hl3
    have h0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
    have h1' : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> rfl
    have h2' : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> rfl
    have h3' : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> rfl
    rw [h0] at hl0; rw [h1'] at hl1; rw [h2'] at hl2; rw [h3'] at hl3
    simp only [S3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      yEntry] at hl0 hl1 hl2 hl3
    dsimp only [S2_4, T3_4, yEntry] at hper heq
    linarith
  have h4 : (immanant ⊤ (repChar repS4_211) B).re ≤ 3 * (permanent B).re := by
    have heq := immanant_top_eq_sum_S4 ![3, -1, -1, 0, 1] (repChar repS4_211) repChar_S4_211 hB.isHermitian hdiag
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    -- Exact identity: `3 per_4 - d_{[2,1,1]} = (per_4 - det_4) + 4 M2_4 + (2 S2_4 + 3 T3_4) ≥ 0`!
    have hhad := hadamard_corr hB hdiag
    have hge1 := one_le_per4 hB hdiag
    have hM2 : 0 ≤ M2_4 B := by
      have hy := yEntry_nonneg B; dsimp [M2_4]
      nlinarith [hy 0 1, hy 2 3, hy 0 2, hy 1 3, hy 0 3, hy 1 2]
    have hs0 := (sharp_fin3_bounds (hB.submatrix ![0, 1, 2]) (fun i => by fin_cases i <;> simp [hdiag])).2.2.1
    have hs1 := (sharp_fin3_bounds (hB.submatrix ![0, 1, 3]) (fun i => by fin_cases i <;> simp [hdiag])).2.2.1
    have hs2 := (sharp_fin3_bounds (hB.submatrix ![0, 2, 3]) (fun i => by fin_cases i <;> simp [hdiag])).2.2.1
    have hs3 := (sharp_fin3_bounds (hB.submatrix ![1, 2, 3]) (fun i => by fin_cases i <;> simp [hdiag])).2.2.1
    simp only [S3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      yEntry] at hs0 hs1 hs2 hs3
    dsimp only [S2_4, T3_4, yEntry] at hper hdet heq
    linarith
  have h5 : (immanant ⊤ (repChar repS4_22) B).re ≤ 2 * (permanent B).re := by
    have heq := immanant_top_eq_sum_S4 ![2, 0, 2, -1, 0] (repChar repS4_22) repChar_S4_22 hB.isHermitian hdiag
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    -- Exact identity: `2 per_4 - d_{[2,2]} = c1^{(01)} + c1^{(02)} + c1^{(03)} ≥ 0`!
    have hHerm : ∀ i j, starRingEnd ℂ (B i j) = B j i := fun i j => by
      have := congrFun (congrFun hB.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using this
    have hc1_bound : ∀ g : Equiv.Perm (Fin 4),
        (1 + yEntry B (g 0) (g 1)) * (1 + yEntry B (g 2) (g 3)) +
        Complex.normSq (B (g 0) (g 2) * B (g 1) (g 3) + B (g 0) (g 3) * B (g 1) (g 2)) ≤ (permanent B).re := by
      intro g
      have hBg : (B.submatrix g g).PosSemidef := hB.submatrix g
      obtain ⟨hdec, _, hc1_nn, hc2⟩ := lieb_crossing_2_2 hBg
      rw [permanent_submatrix_perm g B, hc2] at hdec
      have hp1 := permanent_fin2_herm (hBg.submatrix ![0, 1]).isHermitian
      have hp2 := permanent_fin2_herm (hBg.submatrix ![2, 3]).isHermitian
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, one_mul] at hp1 hp2
      rw [hp1, hp2] at hdec
      have hre := congrArg Complex.re hdec
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.mul_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_im, mul_zero, add_zero, sub_zero, Matrix.submatrix_apply] at hre
      have heq1 : yEntry ((B.submatrix g g).submatrix ![0, 1] ![0, 1]) 0 1 = yEntry B (g 0) (g 1) := rfl
      have heq2 : yEntry ((B.submatrix g g).submatrix ![2, 3] ![2, 3]) 0 1 = yEntry B (g 2) (g 3) := rfl
      rw [heq1, heq2] at hre
      linarith
    have hnsq : ∀ z w : ℂ, Complex.normSq (z + w) = Complex.normSq z + Complex.normSq w + 2 * (z * starRingEnd ℂ w).re := by
      intro z w
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have b1 := hc1_bound 1
    have b2 := hc1_bound (mkP4 0 2 1 3)
    have b3 := hc1_bound (mkP4 0 3 1 2)
    have h2v : mkP4 0 2 1 3 0 = 0 ∧ mkP4 0 2 1 3 1 = 2 ∧ mkP4 0 2 1 3 2 = 1 ∧ mkP4 0 2 1 3 3 = 3 := by decide
    have h3v : mkP4 0 3 1 2 0 = 0 ∧ mkP4 0 3 1 2 1 = 3 ∧ mkP4 0 3 1 2 2 = 1 ∧ mkP4 0 3 1 2 3 = 2 := by decide
    simp only [Equiv.Perm.coe_one, id_eq] at b1
    rw [h2v.1, h2v.2.1, h2v.2.2.1, h2v.2.2.2] at b2
    rw [h3v.1, h3v.2.1, h3v.2.2.1, h3v.2.2.2] at b3
    rw [hnsq] at b1 b2 b3
    simp only [map_mul, hHerm] at b1 b2 b3
    have hc1 : (B 0 2 * B 1 3 * (B 3 0 * B 2 1)).re = (B 0 2 * B 2 1 * B 1 3 * B 3 0).re := by congr 1; ring
    have hc2 : (B 0 1 * B 2 3 * (B 3 0 * B 1 2)).re = (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by congr 1; ring
    have hc3 : (B 0 1 * B 3 2 * (B 2 0 * B 1 3)).re = (B 0 1 * B 1 3 * B 3 2 * B 2 0).re := by congr 1; ring
    rw [hc1] at b1; rw [hc2] at b2; rw [hc3] at b3
    change (1 + yEntry B 0 1) * (1 + yEntry B 2 3) + (yEntry B 0 2 * yEntry B 1 3 + yEntry B 0 3 * yEntry B 1 2 + 2 * (B 0 2 * B 2 1 * B 1 3 * B 3 0).re) ≤ (permanent B).re at b1
    change (1 + yEntry B 0 2) * (1 + yEntry B 1 3) + (yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 2 1 + 2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re) ≤ (permanent B).re at b2
    change (1 + yEntry B 0 3) * (1 + yEntry B 1 2) + (yEntry B 0 1 * yEntry B 3 2 + yEntry B 0 2 * yEntry B 3 1 + 2 * (B 0 1 * B 1 3 * B 3 2 * B 2 0).re) ≤ (permanent B).re at b3
    rw [yEntry_symm hB.isHermitian 2 1] at b2
    rw [yEntry_symm hB.isHermitian 3 2, yEntry_symm hB.isHermitian 3 1] at b3
    dsimp only [S2_4, M2_4, T4_4] at hper heq
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Character completeness for `S_4`: EVERY irreducible rep of `S_4` has the same character as
one of `repS4_4, repS4_1111, repS4_22, repS4_31, repS4_211`! -/
theorem S4_irred_corr
    {d : ℕ} (ρ : (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant ⊤ (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  let degs : Fin 5 → ℕ := ![1, 1, 2, 3, 3]
  let reps : ∀ i : Fin 5, (⊤ : Subgroup (Equiv.Perm (Fin 4))) →* Matrix (Fin (degs i)) (Fin (degs i)) ℂ :=
    fun i => match i with
      | 0 => repS4_4
      | 1 => repS4_1111
      | 2 => repS4_22
      | 3 => repS4_31
      | 4 => repS4_211
  have hparseval : ∀ f : (⊤ : Subgroup (Equiv.Perm (Fin 4))) → ℂ, (∀ g h, f (g * h * g⁻¹) = f h) →
      ∑ i : Fin 5, Complex.normSq (charInner f (repChar (reps i))) =
        (Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 4))) : ℝ)⁻¹ * ∑ g, Complex.normSq (f g) := by
    intro f hcf
    -- Every element in `S_4` is conjugate to its canonical representative for `ctype4`!
    let repElem : Fin 5 → Equiv.Perm (Fin 4) := ![mkP4 0 1 2 3, mkP4 1 0 2 3, mkP4 1 0 3 2, mkP4 1 2 0 3, mkP4 1 2 3 0]
    have hconj_bool : L_S4_all.all (fun σ => L_S4_all.any (fun g => decide (g * repElem (ctype4 σ) * g⁻¹ = σ))) = true := by decide
    have hconj_all : ∀ σ ∈ L_S4_all, ∃ g ∈ L_S4_all, g * repElem (ctype4 σ) * g⁻¹ = σ := by
      intro σ hσ
      obtain ⟨g, hg, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hconj_bool σ hσ)
      exact ⟨g, hg, of_decide_eq_true hEq⟩
    have hf_const : ∀ σ : (⊤ : Subgroup (Equiv.Perm (Fin 4))), f σ = f ⟨repElem (ctype4 σ.1), Subgroup.mem_top _⟩ := by
      intro σ
      obtain ⟨g, _, hg⟩ := hconj_all σ.1 (List.mem_toFinset.mp (L_S4_all_univ ▸ Finset.mem_univ σ.1))
      have h1 := hcf ⟨g, Subgroup.mem_top _⟩ ⟨repElem (ctype4 σ.1), Subgroup.mem_top _⟩
      have hEq : (⟨g, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 4)))) *
          ⟨repElem (ctype4 σ.1), Subgroup.mem_top _⟩ * (⟨g, Subgroup.mem_top _⟩)⁻¹ = σ :=
        Subtype.ext hg
      rw [hEq] at h1; exact h1
    let z : Fin 5 → ℂ := fun c => f ⟨repElem c, Subgroup.mem_top _⟩
    have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 4))) = 24 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _),
        Fintype.card_perm, Fintype.card_fin]; decide
    have hsum_top : ∀ F : (⊤ : Subgroup (Equiv.Perm (Fin 4))) → ℂ,
        (∀ σ, F σ = F ⟨repElem (ctype4 σ.1), Subgroup.mem_top _⟩) →
        ∑ σ : (⊤ : Subgroup (Equiv.Perm (Fin 4))), F σ =
          F ⟨repElem 0, Subgroup.mem_top _⟩ + 6 * F ⟨repElem 1, Subgroup.mem_top _⟩ +
          3 * F ⟨repElem 2, Subgroup.mem_top _⟩ + 8 * F ⟨repElem 3, Subgroup.mem_top _⟩ +
          6 * F ⟨repElem 4, Subgroup.mem_top _⟩ := by
      intro F hF
      let e : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≃ Equiv.Perm (Fin 4) :=
        Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _
      rw [Fintype.sum_equiv e F (fun σ => F ⟨repElem (ctype4 σ), Subgroup.mem_top _⟩) (fun σ => hF σ)]
      rw [L_S4_all_univ, List.sum_toFinset _ L_S4_all_nodup]
      simp only [L_S4_all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hct :
          ctype4 (mkP4 0 1 2 3) = 0 ∧
          ctype4 (mkP4 1 0 2 3) = 1 ∧ ctype4 (mkP4 2 1 0 3) = 1 ∧ ctype4 (mkP4 3 1 2 0) = 1 ∧
          ctype4 (mkP4 0 2 1 3) = 1 ∧ ctype4 (mkP4 0 3 2 1) = 1 ∧ ctype4 (mkP4 0 1 3 2) = 1 ∧
          ctype4 (mkP4 1 0 3 2) = 2 ∧ ctype4 (mkP4 2 3 0 1) = 2 ∧ ctype4 (mkP4 3 2 1 0) = 2 ∧
          ctype4 (mkP4 1 2 0 3) = 3 ∧ ctype4 (mkP4 2 0 1 3) = 3 ∧ ctype4 (mkP4 1 3 2 0) = 3 ∧
          ctype4 (mkP4 3 0 2 1) = 3 ∧ ctype4 (mkP4 2 1 3 0) = 3 ∧ ctype4 (mkP4 3 1 0 2) = 3 ∧
          ctype4 (mkP4 0 2 3 1) = 3 ∧ ctype4 (mkP4 0 3 1 2) = 3 ∧
          ctype4 (mkP4 1 2 3 0) = 4 ∧ ctype4 (mkP4 3 0 1 2) = 4 ∧ ctype4 (mkP4 1 3 0 2) = 4 ∧
          ctype4 (mkP4 2 0 3 1) = 4 ∧ ctype4 (mkP4 2 3 1 0) = 4 ∧ ctype4 (mkP4 3 2 0 1) = 4 := by decide
      simp only [hct]; ring
    have hsum_topR : ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 4))), Complex.normSq (f g) =
        Complex.normSq (z 0) + 6 * Complex.normSq (z 1) + 3 * Complex.normSq (z 2) +
        8 * Complex.normSq (z 3) + 6 * Complex.normSq (z 4) := by
      have hC := hsum_top (fun g => ((Complex.normSq (f g) : ℝ) : ℂ)) (fun σ => by rw [hf_const σ])
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hre
    have hinner : ∀ (i : Fin 5) (w : Fin 5 → ℝ),
        (∀ σ, repChar (reps i) σ = ((w (ctype4 σ.1) : ℝ) : ℂ)) →
        charInner f (repChar (reps i)) =
          (24 : ℂ)⁻¹ * (w 0 * z 0 + 6 * w 1 * z 1 + 3 * w 2 * z 2 + 8 * w 3 * z 3 + 6 * w 4 * z 4) := by
      intro i w hw
      unfold charInner
      rw [hcard]
      congr 1
      have hct_rep : ∀ c : Fin 5, ctype4 (repElem c) = c := by decide
      rw [hsum_top (fun σ => f σ * starRingEnd ℂ (repChar (reps i) σ)) (fun σ => by
        rw [hf_const σ, hw σ, hw ⟨repElem (ctype4 σ.1), Subgroup.mem_top _⟩, hct_rep])]
      simp only [hw, hct_rep, Complex.conj_ofReal]
      dsimp [z]; ring
    have hi0 := hinner 0 ![1, 1, 1, 1, 1] (fun σ => by
      change repChar repS4_4 σ = _
      simp only [repChar, repS4_4, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
      generalize ctype4 σ.1 = c; fin_cases c <;> norm_num)
    have hi1 := hinner 1 ![1, -1, 1, 1, -1] repChar_S4_1111
    have hi2 := hinner 2 ![2, 0, 2, -1, 0] repChar_S4_22
    have hi3 := hinner 3 ![3, 1, -1, 0, -1] repChar_S4_31
    have hi4 := hinner 4 ![3, -1, -1, 0, 1] repChar_S4_211
    rw [Fin.sum_univ_five, hi0, hi1, hi2, hi3, hi4, hcard, hsum_topR]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
    ring
  obtain ⟨i, hi⟩ := irredChar_mem_of_parseval degs reps hparseval ρ hρ
  have hd_eq : d = degs i := by
    have h1 := congrFun hi 1
    rw [repChar_one, repChar_one] at h1
    exact_mod_cast h1
  rw [hi, hd_eq]
  have hfive := S4_five_immanants_le_per4 hB hdiag
  fin_cases i
  · change _ ≤ ((1 : ℕ) : ℝ) * _; rw [Nat.cast_one]; exact hfive.1
  · change _ ≤ ((1 : ℕ) : ℝ) * _; rw [Nat.cast_one]; exact hfive.2.1
  · exact hfive.2.2.2.2
  · exact hfive.2.2.1
  · exact hfive.2.2.2.1

/-! #### 3. Transitive 2-Subgroups `V_4`, `C_4`, and `D_4` -/

def V4Subgroup : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.closure {mkP4 1 0 3 2, mkP4 2 3 0 1}
def C4Subgroup : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (mkP4 1 2 3 0)
def D4Subgroup : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.closure {mkP4 1 2 3 0, mkP4 2 1 0 3}

/-- Universal character bound `|repChar ρ σ| ≤ d` for ANY matrix representation `ρ` of a finite group. -/
lemma norm_repChar_le_deg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    ‖repChar ρ g‖ ≤ (d : ℝ) := by
  obtain ⟨σU, hU, hχ⟩ := weyl_unitarian_trick ρ
  rw [← hχ g, repChar, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hent : ∀ i : Fin d, ‖(σU g) i i‖ ≤ 1 := by
    intro i
    have hcol : ∑ k : Fin d, Complex.normSq ((σU g) k i) = 1 := by
      have h1 := congrFun (congrFun (hU g) i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, RCLike.star_def] at h1
      have hre := congrArg Complex.re h1
      simp only [Complex.re_sum, Complex.one_re] at hre
      have hterm : ∀ k : Fin d, (starRingEnd ℂ ((σU g) k i) * (σU g) k i).re =
          Complex.normSq ((σU g) k i) := fun k => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simp_rw [hterm] at hre; exact hre
    have hle : Complex.normSq ((σU g) i i) ≤ 1 := by
      have := Finset.single_le_sum (f := fun k => Complex.normSq ((σU g) k i))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      linarith
    rw [Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg ((σU g) i i)]
  calc ‖∑ i : Fin d, (σU g) i i‖ ≤ ∑ i : Fin d, ‖(σU g) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hent i
    _ = (d : ℝ) := by simp

/-- Universal triangle inequality for ANY matrix rep of `H`:
`(immanant H (repChar ρ) B).re ≤ d * ∑ σ : H, ‖∏ i, B i (σ.1 i)‖`! -/
lemma immanant_re_le_deg_mul_modsum {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Equiv.Perm n)) {d : ℕ}
    (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (B : Matrix n n ℂ) :
    (immanant H (repChar ρ) B).re ≤ (d : ℝ) * ∑ σ : H, ‖∏ i : n, B i (σ.1 i)‖ := by
  classical
  unfold immanant
  rw [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum; intro σ _
  calc (repChar ρ σ * ∏ i : n, B i (σ.1 i)).re
      ≤ ‖repChar ρ σ * ∏ i : n, B i (σ.1 i)‖ := Complex.re_le_norm _
    _ = ‖repChar ρ σ‖ * ‖∏ i : n, B i (σ.1 i)‖ := norm_mul _ _
    _ ≤ (d : ℝ) * ‖∏ i : n, B i (σ.1 i)‖ :=
        mul_le_mul_of_nonneg_right (norm_repChar_le_deg ρ σ) (norm_nonneg _)

/-- ALL representations of `V_4` satisfy Lieb's inequality in 10 lines via `1 + M2_4 ≤ per_4`! -/
theorem V4_corr
    {d : ℕ} (ρ : V4Subgroup →* Matrix (Fin d) (Fin d) ℂ)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant V4Subgroup (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  have htri := immanant_re_le_deg_mul_modsum V4Subgroup ρ B
  let L : List (Equiv.Perm (Fin 4)) := [mkP4 0 1 2 3, mkP4 1 0 3 2, mkP4 2 3 0 1, mkP4 3 2 1 0]
  have hV4_mem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ V4Subgroup ↔ σ ∈ L := by
    have hcl_b : L.all (fun a => L.all (fun b => L.any (fun c => decide (a * b = c)))) = true := by decide
    have hinv_b : L.all (fun a => L.any (fun c => decide (a⁻¹ = c))) = true := by decide
    have hcl : ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := fun a ha b hb => by
      obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_b a ha) b hb)
      exact of_decide_eq_true hEq ▸ hc
    have hinv : ∀ a ∈ L, a⁻¹ ∈ L := fun a ha => by
      obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hinv_b a ha)
      exact of_decide_eq_true hEq ▸ hc
    intro σ
    constructor
    · intro h
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ h
      · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> decide
      · decide
      · intro x y _ _ hx hy; exact hcl x hx y hy
      · intro x _ hx; exact hinv x hx
    · intro h
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · rw [show mkP4 0 1 2 3 = 1 by decide]; exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · have : mkP4 3 2 1 0 = mkP4 1 0 3 2 * mkP4 2 3 0 1 := by decide
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  have hsum : ∑ σ : V4Subgroup, ‖∏ i : Fin 4, B i (σ.1 i)‖ = 1 + M2_4 B := by
    have hbij : ∑ σ : V4Subgroup, ‖∏ i : Fin 4, B i (σ.1 i)‖ =
        ∑ σ ∈ L.toFinset, ‖∏ i : Fin 4, B i (σ i)‖ :=
      Finset.sum_nbij Subtype.val
        (fun σ _ => List.mem_toFinset.mpr ((hV4_mem σ.1).mp σ.2))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun τ hτ => ⟨⟨τ, (hV4_mem τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, List.sum_toFinset _ (by decide : L.Nodup)]
    have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
      have := congrFun (congrFun hB.isHermitian.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
    have hn : ∀ i j, ‖B i j * B j i‖ = yEntry B i j := fun i j => by
      rw [hHerm i j, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]; rfl
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four]
    have e0 : mkP4 0 1 2 3 0 = 0 ∧ mkP4 0 1 2 3 1 = 1 ∧ mkP4 0 1 2 3 2 = 2 ∧ mkP4 0 1 2 3 3 = 3 := by decide
    have e1 : mkP4 1 0 3 2 0 = 1 ∧ mkP4 1 0 3 2 1 = 0 ∧ mkP4 1 0 3 2 2 = 3 ∧ mkP4 1 0 3 2 3 = 2 := by decide
    have e2 : mkP4 2 3 0 1 0 = 2 ∧ mkP4 2 3 0 1 1 = 3 ∧ mkP4 2 3 0 1 2 = 0 ∧ mkP4 2 3 0 1 3 = 1 := by decide
    have e3 : mkP4 3 2 1 0 0 = 3 ∧ mkP4 3 2 1 0 1 = 2 ∧ mkP4 3 2 1 0 2 = 1 ∧ mkP4 3 2 1 0 3 = 0 := by decide
    rw [e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
      e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2]
    simp only [hdiag, one_mul, norm_one, add_zero]
    have hn2 : ∀ i j, ‖B i j‖ * ‖B j i‖ = yEntry B i j := fun i j => by rw [← norm_mul, hn i j]
    simp only [norm_mul]
    rw [show ‖B 0 1‖ * ‖B 1 0‖ * ‖B 2 3‖ * ‖B 3 2‖ = (‖B 0 1‖ * ‖B 1 0‖) * (‖B 2 3‖ * ‖B 3 2‖) by ring,
      show ‖B 0 2‖ * ‖B 1 3‖ * ‖B 2 0‖ * ‖B 3 1‖ = (‖B 0 2‖ * ‖B 2 0‖) * (‖B 1 3‖ * ‖B 3 1‖) by ring,
      show ‖B 0 3‖ * ‖B 1 2‖ * ‖B 2 1‖ * ‖B 3 0‖ = (‖B 0 3‖ * ‖B 3 0‖) * (‖B 1 2‖ * ‖B 2 1‖) by ring,
      hn2, hn2, hn2, hn2, hn2, hn2]
    dsimp [M2_4]; ring
  rw [hsum] at htri
  have hle := one_add_M2_le_per4 hB hdiag
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- ALL representations of `C_4` satisfy Lieb's inequality in 12 lines via `1 + M2_4 ≤ per_4`! -/
theorem C4_corr
    {d : ℕ} (ρ : C4Subgroup →* Matrix (Fin d) (Fin d) ℂ)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant C4Subgroup (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  have htri := immanant_re_le_deg_mul_modsum C4Subgroup ρ B
  let L : List (Equiv.Perm (Fin 4)) := [mkP4 0 1 2 3, mkP4 1 2 3 0, mkP4 2 3 0 1, mkP4 3 0 1 2]
  have hC4_mem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ C4Subgroup ↔ σ ∈ L := by
    intro σ
    constructor
    · intro h
      rw [C4Subgroup, Subgroup.mem_zpowers_iff] at h
      obtain ⟨m, rfl⟩ := h
      have h4 : mkP4 1 2 3 0 ^ (4 : ℕ) = 1 := by decide
      have hmod : mkP4 1 2 3 0 ^ m = mkP4 1 2 3 0 ^ (m % 4) := by
        have := Int.emod_add_mul_ediv m 4
        conv_lhs => rw [← this, add_comm, _root_.zpow_add, _root_.zpow_mul]
        have h4z : mkP4 1 2 3 0 ^ (4 : ℤ) = 1 := by exact_mod_cast h4
        rw [h4z, _root_.one_zpow, one_mul]
      rw [hmod]
      have hge : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
      have hlt : (m % 4).toNat < 4 := by omega
      rw [show m % 4 = ((m % 4).toNat : ℤ) from (Int.toNat_of_nonneg hge).symm, zpow_natCast]
      interval_cases (m % 4).toNat <;> decide
    · intro h
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · rw [show mkP4 0 1 2 3 = 1 by decide]; exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
      · have : mkP4 2 3 0 1 = mkP4 1 2 3 0 * mkP4 1 2 3 0 := by decide
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
      · have : mkP4 3 0 1 2 = (mkP4 1 2 3 0)⁻¹ := by decide
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have hsum : ∑ σ : C4Subgroup, ‖∏ i : Fin 4, B i (σ.1 i)‖ ≤ 1 + M2_4 B := by
    have hbij : ∑ σ : C4Subgroup, ‖∏ i : Fin 4, B i (σ.1 i)‖ =
        ∑ σ ∈ L.toFinset, ‖∏ i : Fin 4, B i (σ i)‖ :=
      Finset.sum_nbij Subtype.val
        (fun σ _ => List.mem_toFinset.mpr ((hC4_mem σ.1).mp σ.2))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun τ hτ => ⟨⟨τ, (hC4_mem τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, List.sum_toFinset _ (by decide : L.Nodup)]
    have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
      have := congrFun (congrFun hB.isHermitian.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
    have hns : ∀ i j, ‖B j i‖ = ‖B i j‖ := fun i j => by rw [hHerm i j, Complex.norm_conj]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four]
    have e0 : mkP4 0 1 2 3 0 = 0 ∧ mkP4 0 1 2 3 1 = 1 ∧ mkP4 0 1 2 3 2 = 2 ∧ mkP4 0 1 2 3 3 = 3 := by decide
    have e1 : mkP4 1 2 3 0 0 = 1 ∧ mkP4 1 2 3 0 1 = 2 ∧ mkP4 1 2 3 0 2 = 3 ∧ mkP4 1 2 3 0 3 = 0 := by decide
    have e2 : mkP4 2 3 0 1 0 = 2 ∧ mkP4 2 3 0 1 1 = 3 ∧ mkP4 2 3 0 1 2 = 0 ∧ mkP4 2 3 0 1 3 = 1 := by decide
    have e3 : mkP4 3 0 1 2 0 = 3 ∧ mkP4 3 0 1 2 1 = 0 ∧ mkP4 3 0 1 2 2 = 1 ∧ mkP4 3 0 1 2 3 = 2 := by decide
    rw [e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
      e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2]
    simp only [hdiag, one_mul, norm_one, add_zero, norm_mul, hns 0 3, hns 0 1, hns 1 2, hns 2 3, hns 0 2, hns 1 3]
    have hy : ∀ i j, yEntry B i j = ‖B i j‖ ^ 2 := fun i j => by rw [yEntry, Complex.normSq_eq_norm_sq]
    dsimp [M2_4]; simp only [hy]
    nlinarith [sq_nonneg (‖B 0 1‖ * ‖B 2 3‖ - ‖B 0 3‖ * ‖B 1 2‖)]
  have hle := one_add_M2_le_per4 hB hdiag
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith

/-- Exterior-square Cauchy-Schwarz inequality (zero matrix inversion!):
for any `4 × 4` PSD matrix `B`, `|det(B[{0,2}|{1,3}])|² ≤ det(B[{0,2}]) * det(B[{1,3}])`! -/
lemma exterior_sq_cauchy_schwarz {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) :
    Complex.normSq (B 0 1 * B 2 3 - B 0 3 * B 2 1) ≤
      ((B 0 0 * B 2 2 - B 0 2 * B 2 0).re) * ((B 1 1 * B 3 3 - B 1 3 * B 3 1).re) := by
  obtain ⟨V, hV⟩ := posSemidef_exists_gram hB
  have hV_sum : ∀ i j : Fin 4, ∑ r : Fin 4, starRingEnd ℂ (V r i) * V r j = B i j := fun i j => by
    rw [hV, Matrix.mul_apply]; apply Finset.sum_congr rfl; intro r _; simp [Matrix.conjTranspose_apply]
  let wA : Fin 4 × Fin 4 → ℂ := fun p => V p.1 0 * V p.2 2 - V p.1 2 * V p.2 0
  let wB : Fin 4 × Fin 4 → ℂ := fun p => V p.1 1 * V p.2 3 - V p.1 3 * V p.2 1
  have hdot : ∀ a b c d : Fin 4,
      ∑ p : Fin 4 × Fin 4, starRingEnd ℂ (V p.1 a * V p.2 b - V p.1 b * V p.2 a) *
        (V p.1 c * V p.2 d - V p.1 d * V p.2 c) =
      2 * (B a c * B b d - B a d * B b c) := by
    intro a b c d
    rw [Fintype.sum_prod_type]
    have hexp : ∀ r s : Fin 4,
        starRingEnd ℂ (V r a * V s b - V r b * V s a) * (V r c * V s d - V r d * V s c) =
          (starRingEnd ℂ (V r a) * V r c) * (starRingEnd ℂ (V s b) * V s d) -
          (starRingEnd ℂ (V r a) * V r d) * (starRingEnd ℂ (V s b) * V s c) -
          (starRingEnd ℂ (V r b) * V r c) * (starRingEnd ℂ (V s a) * V s d) +
          (starRingEnd ℂ (V r b) * V r d) * (starRingEnd ℂ (V s a) * V s c) := by
      intro r s; simp only [map_sub, map_mul]; ring
    have hfac : ∀ u1 v1 u2 v2 : Fin 4,
        ∑ r : Fin 4, ∑ s : Fin 4, (starRingEnd ℂ (V r u1) * V r v1) * (starRingEnd ℂ (V s u2) * V s v2) =
          B u1 v1 * B u2 v2 := fun u1 v1 u2 v2 => by
      simp_rw [← Finset.mul_sum, hV_sum, ← Finset.sum_mul, hV_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hfac]
    ring
  have hAA : ((∑ p : Fin 4 × Fin 4, Complex.normSq (wA p) : ℝ) : ℂ) = 2 * (B 0 0 * B 2 2 - B 0 2 * B 2 0) := by
    have h := hdot 0 2 0 2
    rw [Complex.ofReal_sum]
    convert h using 1; apply Finset.sum_congr rfl; intro p _; rw [mul_comm, Complex.mul_conj]
  have hBB : ((∑ p : Fin 4 × Fin 4, Complex.normSq (wB p) : ℝ) : ℂ) = 2 * (B 1 1 * B 3 3 - B 1 3 * B 3 1) := by
    have h := hdot 1 3 1 3
    rw [Complex.ofReal_sum]
    convert h using 1; apply Finset.sum_congr rfl; intro p _; rw [mul_comm, Complex.mul_conj]
  have hAB : ∑ p : Fin 4 × Fin 4, starRingEnd ℂ (wA p) * wB p = 2 * (B 0 1 * B 2 3 - B 0 3 * B 2 1) := hdot 0 2 1 3
  -- Complex Cauchy-Schwarz: `|∑ conj(wA p) wB p|² ≤ (∑ |wA p|²)(∑ |wB p|²)` via `∑_{p,q} |wA p * wB q - wA q * wB p|² ≥ 0`!
  have hcs : Complex.normSq (∑ p : Fin 4 × Fin 4, starRingEnd ℂ (wA p) * wB p) ≤
      (∑ p : Fin 4 × Fin 4, Complex.normSq (wA p)) * (∑ p : Fin 4 × Fin 4, Complex.normSq (wB p)) := by
    have hnn : 0 ≤ ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, Complex.normSq (wA p * wB q - wA q * wB p) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hid : ((∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, Complex.normSq (wA p * wB q - wA q * wB p) : ℝ) : ℂ) =
        2 * (((∑ p, Complex.normSq (wA p)) * (∑ p, Complex.normSq (wB p)) : ℝ) : ℂ) -
        2 * ((Complex.normSq (∑ p, starRingEnd ℂ (wA p) * wB p) : ℝ) : ℂ) := by
      have hexp : ∀ p q : Fin 4 × Fin 4, ((Complex.normSq (wA p * wB q - wA q * wB p) : ℝ) : ℂ) =
          (starRingEnd ℂ (wA p) * wA p) * (starRingEnd ℂ (wB q) * wB q) +
          (starRingEnd ℂ (wB p) * wB p) * (starRingEnd ℂ (wA q) * wA q) -
          (starRingEnd ℂ (wA p) * wB p) * (wA q * starRingEnd ℂ (wB q)) -
          (wA p * starRingEnd ℂ (wB p)) * (starRingEnd ℂ (wA q) * wB q) := by
        intro p q; rw [← Complex.mul_conj]; simp only [map_sub, map_mul]; ring
      simp only [Complex.ofReal_sum, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hf : ∀ f g : Fin 4 × Fin 4 → ℂ, ∑ p, ∑ q, f p * g q = (∑ p, f p) * (∑ q, g q) := fun f g => by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
      simp only [hf]
      have h1 : ∑ p, starRingEnd ℂ (wA p) * wA p = ((∑ p, Complex.normSq (wA p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro p _; rw [mul_comm, Complex.mul_conj]
      have h2 : ∑ p, starRingEnd ℂ (wB p) * wB p = ((∑ p, Complex.normSq (wB p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro p _; rw [mul_comm, Complex.mul_conj]
      have h3 : ∑ p, wA p * starRingEnd ℂ (wB p) = starRingEnd ℂ (∑ p, starRingEnd ℂ (wA p) * wB p) := by
        simp only [map_sum, map_mul, starRingEnd_self_apply]
      rw [h1, h2, h3, Complex.ofReal_mul]
      rw [← Complex.mul_conj (∑ p, starRingEnd ℂ (wA p) * wB p)]
      ring
    have hre := congrArg Complex.re hid
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  rw [hAB, Complex.normSq_mul] at hcs
  have hAA_re := congrArg Complex.re hAA
  have hBB_re := congrArg Complex.re hBB
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hAA_re hBB_re
  have h2sq : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [h2sq, hAA_re, hBB_re] at hcs
  linarith

/-- ALL irreducible representations of `D_4 = ⟨(0 1 2 3), (0 2)⟩` satisfy Lieb's inequality! -/
theorem D4_irred_corr
    {d : ℕ} (ρ : D4Subgroup →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant D4Subgroup (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  -- List all 8 elements of `D4Subgroup`!
  let L8 : List (Equiv.Perm (Fin 4)) :=
    [mkP4 0 1 2 3, mkP4 2 1 0 3, mkP4 0 3 2 1, mkP4 2 3 0 1,
     mkP4 1 0 3 2, mkP4 3 2 1 0, mkP4 1 2 3 0, mkP4 3 0 1 2]
  have hD4_mem : ∀ σ : Equiv.Perm (Fin 4), σ ∈ D4Subgroup ↔ σ ∈ L8 := by
    have hcl_b : L8.all (fun a => L8.all (fun b => L8.any (fun c => decide (a * b = c)))) = true := by decide
    have hinv_b : L8.all (fun a => L8.any (fun c => decide (a⁻¹ = c))) = true := by decide
    have hcl : ∀ a ∈ L8, ∀ b ∈ L8, a * b ∈ L8 := fun a ha b hb => by
      obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_b a ha) b hb)
      exact of_decide_eq_true hEq ▸ hc
    have hinv : ∀ a ∈ L8, a⁻¹ ∈ L8 := fun a ha => by
      obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hinv_b a ha)
      exact of_decide_eq_true hEq ▸ hc
    intro σ
    constructor
    · intro h
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ h
      · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> decide
      · decide
      · intro x y _ _ hx hy; exact hcl x hx y hy
      · intro x _ hx; exact hinv x hx
    · intro h
      have hr : mkP4 1 2 3 0 ∈ D4Subgroup := Subgroup.subset_closure (Set.mem_insert _ _)
      have hs : mkP4 2 1 0 3 ∈ D4Subgroup := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show mkP4 0 1 2 3 = 1 by decide]; exact Subgroup.one_mem _
      · exact hs
      · have : mkP4 0 3 2 1 = mkP4 1 2 3 0 * mkP4 1 2 3 0 * mkP4 2 1 0 3 := by decide
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr hr) hs
      · have : mkP4 2 3 0 1 = mkP4 1 2 3 0 * mkP4 1 2 3 0 := by decide
        rw [this]; exact Subgroup.mul_mem _ hr hr
      · have : mkP4 1 0 3 2 = mkP4 2 1 0 3 * mkP4 1 2 3 0 := by decide
        rw [this]; exact Subgroup.mul_mem _ hs hr
      · have : mkP4 3 2 1 0 = mkP4 1 2 3 0 * mkP4 2 1 0 3 := by decide
        rw [this]; exact Subgroup.mul_mem _ hr hs
      · exact hr
      · have : mkP4 3 0 1 2 = (mkP4 1 2 3 0)⁻¹ := by decide
        rw [this]; exact Subgroup.inv_mem _ hr
  -- The 5 conjugacy classes of `D_4`: `{e}`, `{(02)(13)}`, `{(02), (13)}`, `{(01)(23), (03)(12)}`, `{(0123), (0321)}`
  let cD4 (σ : Equiv.Perm (Fin 4)) : Fin 5 :=
    if σ = mkP4 0 1 2 3 then 0
    else if σ = mkP4 2 3 0 1 then 1
    else if σ = mkP4 2 1 0 3 ∨ σ = mkP4 0 3 2 1 then 2
    else if σ = mkP4 1 0 3 2 ∨ σ = mkP4 3 2 1 0 then 3
    else 4
  -- Define all 5 irreducible representations of `D_4`!
  let chi1D (s1 s2 : ℝ) (σ : D4Subgroup) : ℂ :=
    match cD4 σ.1 with
    | 0 => 1
    | 1 => 1
    | 2 => (s1 : ℂ)
    | 3 => (s2 : ℂ)
    | 4 => ((s1 * s2 : ℝ) : ℂ)
  let mk1D (s1 s2 : ℤ) (hs1 : s1 * s1 = 1) (hs2 : s2 * s2 = 1) : D4Subgroup →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun σ =>
        let v : ℤ := match cD4 σ.1 with
          | 0 => 1 | 1 => 1 | 2 => s1 | 3 => s2 | 4 => s1 * s2
        (v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      map_one' := by
        have h1 : cD4 1 = 0 := by decide
        simp [h1]
      map_mul' := fun σ τ => by
        have h1 := (hD4_mem σ.1).mp σ.2
        have h2 := (hD4_mem τ.1).mp τ.2
        have hs1_c : s1 = 1 ∨ s1 = -1 := by
          have : (s1 - 1) * (s1 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        have hs2_c : s2 = 1 ∨ s2 = -1 := by
          have : (s2 - 1) * (s2 + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
        have hmul_val :
            (match cD4 (σ.1 * τ.1) with | 0 => 1 | 1 => 1 | 2 => s1 | 3 => s2 | 4 => s1 * s2) =
            (match cD4 σ.1 with | 0 => 1 | 1 => 1 | 2 => s1 | 3 => s2 | 4 => s1 * s2) *
            (match cD4 τ.1 with | 0 => 1 | 1 => 1 | 2 => s1 | 3 => s2 | 4 => s1 * s2) := by
          rcases hs1_c with rfl | rfl <;> rcases hs2_c with rfl | rfl
          · have hb : L8.all (fun a => L8.all (fun b => decide (
              (match cD4 (a * b) with | 0 => (1 : ℤ) | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 * 1) =
              (match cD4 a with | 0 => (1 : ℤ) | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 * 1) *
              (match cD4 b with | 0 => (1 : ℤ) | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 * 1)))) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb σ.1 h1) τ.1 h2)
          · have hb : L8.all (fun a => L8.all (fun b => decide (
              (match cD4 (a * b) with | 0 => (1 : ℤ) | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 * (-1)) =
              (match cD4 a with | 0 => (1 : ℤ) | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 * (-1)) *
              (match cD4 b with | 0 => (1 : ℤ) | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 * (-1))))) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb σ.1 h1) τ.1 h2)
          · have hb : L8.all (fun a => L8.all (fun b => decide (
              (match cD4 (a * b) with | 0 => (1 : ℤ) | 1 => 1 | 2 => -1 | 3 => 1 | 4 => (-1) * 1) =
              (match cD4 a with | 0 => (1 : ℤ) | 1 => 1 | 2 => -1 | 3 => 1 | 4 => (-1) * 1) *
              (match cD4 b with | 0 => (1 : ℤ) | 1 => 1 | 2 => -1 | 3 => 1 | 4 => (-1) * 1)))) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb σ.1 h1) τ.1 h2)
          · have hb : L8.all (fun a => L8.all (fun b => decide (
              (match cD4 (a * b) with | 0 => (1 : ℤ) | 1 => 1 | 2 => -1 | 3 => -1 | 4 => (-1) * (-1)) =
              (match cD4 a with | 0 => (1 : ℤ) | 1 => 1 | 2 => -1 | 3 => -1 | 4 => (-1) * (-1)) *
              (match cD4 b with | 0 => (1 : ℤ) | 1 => 1 | 2 => -1 | 3 => -1 | 4 => (-1) * (-1))))) = true := by decide
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb σ.1 h1) τ.1 h2)
        simp only [Subgroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Int.cast_mul, hmul_val]
        rw [mul_comm] }
  -- 2D irrep of `D_4` (geometric dihedral action on `ℝ²`!):
  let d4Mat2Z (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 2) (Fin 2) ℤ :=
    if σ = mkP4 0 1 2 3 then !![1, 0; 0, 1]
    else if σ = mkP4 2 3 0 1 then !![-1, 0; 0, -1]
    else if σ = mkP4 1 2 3 0 then !![0, -1; 1, 0]
    else if σ = mkP4 3 0 1 2 then !![0, 1; -1, 0]
    else if σ = mkP4 2 1 0 3 then !![-1, 0; 0, 1]
    else if σ = mkP4 0 3 2 1 then !![1, 0; 0, -1]
    else if σ = mkP4 1 0 3 2 then !![0, 1; 1, 0]
    else !![0, -1; -1, 0]
  have hd4_one : d4Mat2Z 1 = 1 := by decide
  have hd4_mul_b : L8.all (fun a => L8.all (fun b => decide (d4Mat2Z (a * b) = d4Mat2Z a * d4Mat2Z b))) = true := by decide
  have hd4_mul : ∀ a ∈ L8, ∀ b ∈ L8, d4Mat2Z (a * b) = d4Mat2Z a * d4Mat2Z b := fun a ha b hb =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hd4_mul_b a ha) b hb)
  let rep2D : D4Subgroup →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun σ => (d4Mat2Z σ.1).map (Int.cast : ℤ → ℂ)
      map_one' := by
        ext i j; have h := congrFun (congrFun hd4_one i) j
        simp only [Matrix.map_apply, Subgroup.coe_one, h, Matrix.one_apply]; split_ifs <;> simp
      map_mul' := fun σ τ => by
        ext i j; have h := congrFun (congrFun (hd4_mul σ.1 ((hD4_mem σ.1).mp σ.2) τ.1 ((hD4_mem τ.1).mp τ.2)) i) j
        simp only [Matrix.map_apply, Subgroup.coe_mul, h, Matrix.mul_apply, Int.cast_sum, Int.cast_mul] }
  let degs : Fin 5 → ℕ := ![1, 1, 1, 1, 2]
  let reps : ∀ i : Fin 5, D4Subgroup →* Matrix (Fin (degs i)) (Fin (degs i)) ℂ :=
    fun i => match i with
      | 0 => mk1D 1 1 rfl rfl
      | 1 => mk1D (-1) 1 rfl rfl
      | 2 => mk1D 1 (-1) rfl rfl
      | 3 => mk1D (-1) (-1) rfl rfl
      | 4 => rep2D
  -- Parseval completeness on the 5 conjugacy classes of `D_4`!
  have hparseval : ∀ f : D4Subgroup → ℂ, (∀ g h, f (g * h * g⁻¹) = f h) →
      ∑ i : Fin 5, Complex.normSq (charInner f (repChar (reps i))) =
        (Fintype.card D4Subgroup : ℝ)⁻¹ * ∑ g, Complex.normSq (f g) := by
    intro f hcf
    let repE : Fin 5 → Equiv.Perm (Fin 4) := ![mkP4 0 1 2 3, mkP4 2 3 0 1, mkP4 2 1 0 3, mkP4 1 0 3 2, mkP4 1 2 3 0]
    have hrep_mem : ∀ c : Fin 5, repE c ∈ D4Subgroup := fun c => (hD4_mem _).mpr (by revert c; decide)
    have hconj_b : L8.all (fun σ => L8.any (fun g => decide (g * repE (cD4 σ) * g⁻¹ = σ))) = true := by decide
    have hconj : ∀ σ ∈ L8, ∃ g ∈ L8, g * repE (cD4 σ) * g⁻¹ = σ := fun σ hσ => by
      obtain ⟨g, hg, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hconj_b σ hσ)
      exact ⟨g, hg, of_decide_eq_true hEq⟩
    have hf_const : ∀ σ : D4Subgroup, f σ = f ⟨repE (cD4 σ.1), hrep_mem (cD4 σ.1)⟩ := by
      intro σ
      obtain ⟨g, hgL, hg⟩ := hconj σ.1 ((hD4_mem σ.1).mp σ.2)
      have h1 := hcf ⟨g, (hD4_mem g).mpr hgL⟩ ⟨repE (cD4 σ.1), hrep_mem (cD4 σ.1)⟩
      have hEq : (⟨g, (hD4_mem g).mpr hgL⟩ : D4Subgroup) * ⟨repE (cD4 σ.1), hrep_mem (cD4 σ.1)⟩ *
          (⟨g, (hD4_mem g).mpr hgL⟩)⁻¹ = σ := Subtype.ext hg
      rw [hEq] at h1; exact h1
    have hcard : Fintype.card D4Subgroup = 8 := by
      have h1 : Fintype.card D4Subgroup = L8.toFinset.card :=
        Finset.card_nbij Subtype.val
          (fun σ _ => List.mem_toFinset.mpr ((hD4_mem σ.1).mp σ.2))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun τ hτ => ⟨⟨τ, (hD4_mem τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
      rw [h1]; decide
    have hsum8 : ∀ F : D4Subgroup → ℂ, (∀ σ, F σ = F ⟨repE (cD4 σ.1), hrep_mem (cD4 σ.1)⟩) →
        ∑ σ : D4Subgroup, F σ =
          F ⟨repE 0, hrep_mem 0⟩ + F ⟨repE 1, hrep_mem 1⟩ +
          2 * F ⟨repE 2, hrep_mem 2⟩ + 2 * F ⟨repE 3, hrep_mem 3⟩ + 2 * F ⟨repE 4, hrep_mem 4⟩ := by
      intro F hF
      have hbij : ∑ σ : D4Subgroup, F σ = ∑ σ ∈ L8.toFinset, F ⟨repE (cD4 σ), hrep_mem (cD4 σ)⟩ :=
        Finset.sum_nbij Subtype.val
          (fun σ _ => List.mem_toFinset.mpr ((hD4_mem σ.1).mp σ.2))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun τ hτ => ⟨⟨τ, (hD4_mem τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
          (fun σ _ => hF σ)
      rw [hbij, List.sum_toFinset _ (by decide : L8.Nodup)]
      simp only [L8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hcv : cD4 (mkP4 0 1 2 3) = 0 ∧ cD4 (mkP4 2 1 0 3) = 2 ∧ cD4 (mkP4 0 3 2 1) = 2 ∧
        cD4 (mkP4 2 3 0 1) = 1 ∧ cD4 (mkP4 1 0 3 2) = 3 ∧ cD4 (mkP4 3 2 1 0) = 3 ∧
        cD4 (mkP4 1 2 3 0) = 4 ∧ cD4 (mkP4 3 0 1 2) = 4 := by decide
      simp only [hcv]; ring
    let z : Fin 5 → ℂ := fun c => f ⟨repE c, hrep_mem c⟩
    have hsumR : ∑ g : D4Subgroup, Complex.normSq (f g) =
        Complex.normSq (z 0) + Complex.normSq (z 1) + 2 * Complex.normSq (z 2) +
        2 * Complex.normSq (z 3) + 2 * Complex.normSq (z 4) := by
      have hC := hsum8 (fun g => ((Complex.normSq (f g) : ℝ) : ℂ)) (fun σ => by rw [hf_const σ])
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hre
    have htr2D : ∀ σ : D4Subgroup, repChar rep2D σ = ((![(2 : ℝ), -2, 0, 0, 0] (cD4 σ.1) : ℝ) : ℂ) := by
      intro σ
      have hZ_b : L8.all (fun a => decide ((d4Mat2Z a).trace = ![(2 : ℤ), -2, 0, 0, 0] (cD4 a))) = true := by decide
      have hZ : (d4Mat2Z σ.1).trace = ![(2 : ℤ), -2, 0, 0, 0] (cD4 σ.1) :=
        of_decide_eq_true (List.all_eq_true.mp hZ_b σ.1 ((hD4_mem σ.1).mp σ.2))
      have ht : repChar rep2D σ = (((d4Mat2Z σ.1).trace : ℤ) : ℂ) := by simp [repChar, rep2D, Matrix.trace]
      rw [ht, hZ]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num
    have htr1D : ∀ s1 s2 : ℤ, ∀ hs1 hs2, ∀ σ : D4Subgroup,
        repChar (mk1D s1 s2 hs1 hs2) σ = ((![(1 : ℝ), 1, (s1 : ℝ), (s2 : ℝ), ((s1 * s2 : ℤ) : ℝ)] (cD4 σ.1) : ℝ) : ℂ) := by
      intro s1 s2 hs1 hs2 σ
      simp only [repChar, mk1D, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, mul_one, Fintype.card_fin, Nat.cast_one]
      generalize cD4 σ.1 = c; fin_cases c <;> simp
    have hinner : ∀ (i : Fin 5) (w : Fin 5 → ℝ),
        (∀ σ, repChar (reps i) σ = ((w (cD4 σ.1) : ℝ) : ℂ)) →
        charInner f (repChar (reps i)) =
          (8 : ℂ)⁻¹ * (w 0 * z 0 + w 1 * z 1 + 2 * w 2 * z 2 + 2 * w 3 * z 3 + 2 * w 4 * z 4) := by
      intro i w hw
      unfold charInner; rw [hcard]; congr 1
      have hct_rep : ∀ c : Fin 5, cD4 (repE c) = c := by decide
      rw [hsum8 (fun σ => f σ * starRingEnd ℂ (repChar (reps i) σ)) (fun σ => by
        rw [hf_const σ, hw σ, hw ⟨repE (cD4 σ.1), hrep_mem (cD4 σ.1)⟩, hct_rep])]
      simp only [hw, hct_rep, Complex.conj_ofReal]; dsimp [z]; ring
    have hi0 := hinner 0 ![1, 1, 1, 1, 1] (by intro σ; change repChar (mk1D 1 1 rfl rfl) σ = _; rw [htr1D 1 1 rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)
    have hi1 := hinner 1 ![1, 1, -1, 1, -1] (by intro σ; change repChar (mk1D (-1) 1 rfl rfl) σ = _; rw [htr1D (-1) 1 rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)
    have hi2 := hinner 2 ![1, 1, 1, -1, -1] (by intro σ; change repChar (mk1D 1 (-1) rfl rfl) σ = _; rw [htr1D 1 (-1) rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)
    have hi3 := hinner 3 ![1, 1, -1, -1, 1] (by intro σ; change repChar (mk1D (-1) (-1) rfl rfl) σ = _; rw [htr1D (-1) (-1) rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)
    have hi4 := hinner 4 ![2, -2, 0, 0, 0] htr2D
    rw [Fin.sum_univ_five, hi0, hi1, hi2, hi3, hi4, hcard, hsumR]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
    ring
  obtain ⟨i, hi⟩ := irredChar_mem_of_parseval degs reps hparseval ρ hρ
  have hd_eq : d = degs i := by
    have h1 := congrFun hi 1; rw [repChar_one, repChar_one] at h1; exact_mod_cast h1
  rw [hi, hd_eq]
  -- Evaluate `(immanant D4Subgroup χ B).re` for any `cD4`-class function `w : Fin 5 → ℝ`!
  have himm_D4 : ∀ (χ : D4Subgroup → ℂ) (w : Fin 5 → ℝ),
      (∀ σ, χ σ = ((w (cD4 σ.1) : ℝ) : ℂ)) →
      (immanant D4Subgroup χ B).re =
        w 0 + w 1 * (yEntry B 0 2 * yEntry B 1 3) +
        w 2 * (yEntry B 0 2 + yEntry B 1 3) +
        w 3 * (yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 1 2) +
        w 4 * (2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re) := by
    intro χ w hw
    unfold immanant
    have hbij : ∑ σ : D4Subgroup, χ σ * ∏ i : Fin 4, B i (σ.1 i) =
        ∑ σ ∈ L8.toFinset, ((w (cD4 σ) : ℝ) : ℂ) * ∏ i : Fin 4, B i (σ i) :=
      Finset.sum_nbij Subtype.val
        (fun σ _ => List.mem_toFinset.mpr ((hD4_mem σ.1).mp σ.2))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun τ hτ => ⟨⟨τ, (hD4_mem τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
        (fun σ _ => by rw [hw σ])
    rw [hbij, List.sum_toFinset _ (by decide : L8.Nodup)]
    have hHerm : ∀ a b, B b a = starRingEnd ℂ (B a b) := fun a b => by
      have := congrFun (congrFun hB.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this.symm
    have hp : ∀ a b, B a b * B b a = ((yEntry B a b : ℝ) : ℂ) := fun a b => by rw [hHerm a b, Complex.mul_conj]; rfl
    have hre_mul : ∀ (r : ℝ) (z : ℂ), (((r : ℝ) : ℂ) * z).re = r * z.re := fun r z => by simp [Complex.mul_re]
    simp only [L8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, Complex.zero_re,
      hre_mul, Fin.prod_univ_four]
    have hcv : cD4 (mkP4 0 1 2 3) = 0 ∧ cD4 (mkP4 2 1 0 3) = 2 ∧ cD4 (mkP4 0 3 2 1) = 2 ∧
      cD4 (mkP4 2 3 0 1) = 1 ∧ cD4 (mkP4 1 0 3 2) = 3 ∧ cD4 (mkP4 3 2 1 0) = 3 ∧
      cD4 (mkP4 1 2 3 0) = 4 ∧ cD4 (mkP4 3 0 1 2) = 4 := by decide
    have e0 : mkP4 0 1 2 3 0 = 0 ∧ mkP4 0 1 2 3 1 = 1 ∧ mkP4 0 1 2 3 2 = 2 ∧ mkP4 0 1 2 3 3 = 3 := by decide
    have e1 : mkP4 2 1 0 3 0 = 2 ∧ mkP4 2 1 0 3 1 = 1 ∧ mkP4 2 1 0 3 2 = 0 ∧ mkP4 2 1 0 3 3 = 3 := by decide
    have e2 : mkP4 0 3 2 1 0 = 0 ∧ mkP4 0 3 2 1 1 = 3 ∧ mkP4 0 3 2 1 2 = 2 ∧ mkP4 0 3 2 1 3 = 1 := by decide
    have e3 : mkP4 2 3 0 1 0 = 2 ∧ mkP4 2 3 0 1 1 = 3 ∧ mkP4 2 3 0 1 2 = 0 ∧ mkP4 2 3 0 1 3 = 1 := by decide
    have e4 : mkP4 1 0 3 2 0 = 1 ∧ mkP4 1 0 3 2 1 = 0 ∧ mkP4 1 0 3 2 2 = 3 ∧ mkP4 1 0 3 2 3 = 2 := by decide
    have e5 : mkP4 3 2 1 0 0 = 3 ∧ mkP4 3 2 1 0 1 = 2 ∧ mkP4 3 2 1 0 2 = 1 ∧ mkP4 3 2 1 0 3 = 0 := by decide
    have e6 : mkP4 1 2 3 0 0 = 1 ∧ mkP4 1 2 3 0 1 = 2 ∧ mkP4 1 2 3 0 2 = 3 ∧ mkP4 1 2 3 0 3 = 0 := by decide
    have e7 : mkP4 3 0 1 2 0 = 3 ∧ mkP4 3 0 1 2 1 = 0 ∧ mkP4 3 0 1 2 2 = 1 ∧ mkP4 3 0 1 2 3 = 2 := by decide
    simp only [hcv, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
      e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2,
      e4.1, e4.2.1, e4.2.2.1, e4.2.2.2, e5.1, e5.2.1, e5.2.2.1, e5.2.2.2,
      e6.1, e6.2.1, e6.2.2.1, e6.2.2.2, e7.1, e7.2.1, e7.2.2.1, e7.2.2.2,
      hdiag, one_mul, mul_one, Complex.one_re]
    have h02 : (B 0 2 * B 2 0).re = yEntry B 0 2 := by rw [hp, Complex.ofReal_re]
    have h13 : (B 1 3 * B 3 1).re = yEntry B 1 3 := by rw [hp, Complex.ofReal_re]
    have h0213 : (B 0 2 * B 1 3 * B 2 0 * B 3 1).re = yEntry B 0 2 * yEntry B 1 3 := by
      rw [show B 0 2 * B 1 3 * B 2 0 * B 3 1 = (B 0 2 * B 2 0) * (B 1 3 * B 3 1) by ring,
        hp, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h0123 : (B 0 1 * B 1 0 * B 2 3 * B 3 2).re = yEntry B 0 1 * yEntry B 2 3 := by
      rw [show B 0 1 * B 1 0 * B 2 3 * B 3 2 = (B 0 1 * B 1 0) * (B 2 3 * B 3 2) by ring,
        hp, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h0312 : (B 0 3 * B 1 2 * B 2 1 * B 3 0).re = yEntry B 0 3 * yEntry B 1 2 := by
      rw [show B 0 3 * B 1 2 * B 2 1 * B 3 0 = (B 0 3 * B 3 0) * (B 1 2 * B 2 1) by ring,
        hp, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hc4 : (B 0 3 * B 1 0 * B 2 1 * B 3 2).re = (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by
      have h : B 0 3 * B 1 0 * B 2 1 * B 3 2 = starRingEnd ℂ (B 0 1 * B 1 2 * B 2 3 * B 3 0) := by
        simp only [map_mul, ← hHerm]; ring
      rw [h, Complex.conj_re]
    rw [h02, h13, h0213, h0123, h0312, hc4]; ring
  -- Helper `(2, 2)` block bounds on `{0, 2}|{1, 3}`, `{0, 1}|{2, 3}`, `{0, 3}|{1, 2}`!
  have hcross02 : (1 + yEntry B 0 2) * (1 + yEntry B 1 3) +
      (yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 1 2 + 2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re) ≤
      (permanent B).re := by
    let g := mkP4 0 2 1 3
    have hBg : (B.submatrix g g).PosSemidef := hB.submatrix g
    obtain ⟨hdec, _, hc1_nn, hc2⟩ := lieb_crossing_2_2 hBg
    rw [permanent_submatrix_perm g B, hc2] at hdec
    have hp1 := permanent_fin2_herm (hBg.submatrix ![0, 1]).isHermitian
    have hp2 := permanent_fin2_herm (hBg.submatrix ![2, 3]).isHermitian
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, one_mul] at hp1 hp2
    rw [hp1, hp2] at hdec
    have hre := congrArg Complex.re hdec
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.mul_re, Complex.one_re, Complex.one_im,
      Complex.ofReal_im, mul_zero, add_zero, sub_zero, Matrix.submatrix_apply] at hre
    have hg : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 1 ∧ g 3 = 3 := by decide
    have hnsq : Complex.normSq (B 0 1 * B 2 3 + B 0 3 * B 2 1) =
        yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 1 2 + 2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by
      have hHerm : ∀ a b, starRingEnd ℂ (B a b) = B b a := fun a b => by
        have := congrFun (congrFun hB.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this
      have h1 : Complex.normSq (B 0 1 * B 2 3 + B 0 3 * B 2 1) =
          Complex.normSq (B 0 1 * B 2 3) + Complex.normSq (B 0 3 * B 2 1) +
          2 * (B 0 1 * B 2 3 * starRingEnd ℂ (B 0 3 * B 2 1)).re := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp only [h1, map_mul, hHerm]
      have hc : (B 0 1 * B 2 3 * (B 3 0 * B 1 2)).re = (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by congr 1; ring
      rw [hc]
      change yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 2 1 + _ = _
      rw [yEntry_symm hB.isHermitian 2 1]
    have heq1 : yEntry ((B.submatrix g g).submatrix ![0, 1] ![0, 1]) 0 1 = yEntry B 0 2 := by
      change yEntry B (g 0) (g 1) = _; rw [hg.1, hg.2.1]
    have heq2 : yEntry ((B.submatrix g g).submatrix ![2, 3] ![2, 3]) 0 1 = yEntry B 1 3 := by
      change yEntry B (g 2) (g 3) = _; rw [hg.2.2.1, hg.2.2.2]
    rw [heq1, heq2, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, hnsq] at hre
    linarith
  have hpair_le : ∀ g : Equiv.Perm (Fin 4),
      (1 + yEntry B (g 0) (g 1)) * (1 + yEntry B (g 2) (g 3)) ≤ (permanent B).re := by
    intro g
    have hBg : (B.submatrix g g).PosSemidef := hB.submatrix g
    have hlb := lieb_block_2_2 hBg
    rw [permanent_submatrix_perm g B] at hlb
    have hp1 := permanent_fin2_herm (hBg.submatrix ![0, 1]).isHermitian
    have hp2 := permanent_fin2_herm (hBg.submatrix ![2, 3]).isHermitian
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdiag, one_mul] at hp1 hp2
    rw [hp1, hp2] at hlb
    have heq1 : yEntry ((B.submatrix g g).submatrix ![0, 1] ![0, 1]) 0 1 = yEntry B (g 0) (g 1) := rfl
    have heq2 : yEntry ((B.submatrix g g).submatrix ![2, 3] ![2, 3]) 0 1 = yEntry B (g 2) (g 3) := rfl
    have hre : ((1 + (yEntry B (g 0) (g 1) : ℂ)) * (1 + (yEntry B (g 2) (g 3) : ℂ))).re =
        (1 + yEntry B (g 0) (g 1)) * (1 + yEntry B (g 2) (g 3)) := by simp [Complex.mul_re]
    rw [heq1, heq2, hre] at hlb
    exact hlb
  have hdetE_norm : Complex.normSq (B 0 1 * B 2 3 - B 0 3 * B 2 1) =
      yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 1 2 - 2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by
    have hHerm : ∀ a b, starRingEnd ℂ (B a b) = B b a := fun a b => by
      have := congrFun (congrFun hB.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this
    have h1 : Complex.normSq (B 0 1 * B 2 3 - B 0 3 * B 2 1) =
        Complex.normSq (B 0 1 * B 2 3) + Complex.normSq (B 0 3 * B 2 1) -
        2 * (B 0 1 * B 2 3 * starRingEnd ℂ (B 0 3 * B 2 1)).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp only [h1, map_mul, hHerm]
    have hc : (B 0 1 * B 2 3 * (B 3 0 * B 1 2)).re = (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by congr 1; ring
    rw [hc]
    change yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 2 1 - _ = _
    rw [yEntry_symm hB.isHermitian 2 1]
  have htr1D_r : ∀ s1 s2 : ℤ, ∀ hs1 hs2, ∀ σ : D4Subgroup,
      repChar (mk1D s1 s2 hs1 hs2) σ = ((![(1 : ℝ), 1, (s1 : ℝ), (s2 : ℝ), ((s1 * s2 : ℤ) : ℝ)] (cD4 σ.1) : ℝ) : ℂ) := by
    intro s1 s2 hs1 hs2 σ
    simp only [repChar, mk1D, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, mul_one, Fintype.card_fin, Nat.cast_one]
    generalize cD4 σ.1 = c; fin_cases c <;> simp
  fin_cases i
  · -- `χ_{+,+}` (`1_{D_4}`): `per(02)*per(13) + |per(E)|² ≤ per_4`!
    change (immanant D4Subgroup (repChar (mk1D 1 1 rfl rfl)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    rw [himm_D4 _ ![1, 1, 1, 1, 1] (by intro σ; rw [htr1D_r 1 1 rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, one_mul]
    linarith [hcross02]
  · -- `χ_{-,+}` (`sgn_{D_4}`): `det(02)*det(13) + |det(E)|² ≤ per_4` via exterior-square Cauchy-Schwarz!
    change (immanant D4Subgroup (repChar (mk1D (-1) 1 rfl rfl)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    rw [himm_D4 _ ![1, 1, -1, 1, -1] (by intro σ; rw [htr1D_r (-1) 1 rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, one_mul]
    have hcs := exterior_sq_cauchy_schwarz hB
    have hHerm : ∀ a b, B b a = starRingEnd ℂ (B a b) := fun a b => by
      have := congrFun (congrFun hB.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this.symm
    have h02 : (B 0 0 * B 2 2 - B 0 2 * B 2 0).re = 1 - yEntry B 0 2 := by
      rw [hdiag 0, hdiag 2, one_mul, hHerm 0 2, Complex.mul_conj]; simp [yEntry]
    have h13 : (B 1 1 * B 3 3 - B 1 3 * B 3 1).re = 1 - yEntry B 1 3 := by
      rw [hdiag 1, hdiag 3, one_mul, hHerm 1 3, Complex.mul_conj]; simp [yEntry]
    rw [h02, h13] at hcs
    have hy02_nn : 0 ≤ yEntry B 0 2 := yEntry_nonneg B 0 2
    have hy13_nn : 0 ≤ yEntry B 1 3 := yEntry_nonneg B 1 3
    have hy02_le : yEntry B 0 2 ≤ 1 := yEntry_le_one hB hdiag 0 2
    have hy13_le : yEntry B 1 3 ≤ 1 := yEntry_le_one hB hdiag 1 3
    have hdetE_le1 : Complex.normSq (B 0 1 * B 2 3 - B 0 3 * B 2 1) ≤ 1 := by nlinarith
    have hdetE_norm_le1 : ‖B 0 1 * B 2 3 - B 0 3 * B 2 1‖ ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq] at hdetE_le1; nlinarith [norm_nonneg (B 0 1 * B 2 3 - B 0 3 * B 2 1)]
    have hdetE_sq_le : Complex.normSq (B 0 1 * B 2 3 - B 0 3 * B 2 1) ≤
        (yEntry B 0 1 + yEntry B 2 3 + yEntry B 0 3 + yEntry B 1 2) / 2 := by
      have h1 : Complex.normSq (B 0 1 * B 2 3 - B 0 3 * B 2 1) ≤ ‖B 0 1 * B 2 3 - B 0 3 * B 2 1‖ := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (B 0 1 * B 2 3 - B 0 3 * B 2 1)]
      have h2 : ‖B 0 1 * B 2 3 - B 0 3 * B 2 1‖ ≤ ‖B 0 1‖ * ‖B 2 3‖ + ‖B 0 3‖ * ‖B 2 1‖ := by
        calc ‖B 0 1 * B 2 3 - B 0 3 * B 2 1‖ ≤ ‖B 0 1 * B 2 3‖ + ‖B 0 3 * B 2 1‖ := norm_sub_le _ _
          _ = ‖B 0 1‖ * ‖B 2 3‖ + ‖B 0 3‖ * ‖B 2 1‖ := by rw [norm_mul, norm_mul]
      have h21 : ‖B 2 1‖ = ‖B 1 2‖ := by rw [hHerm 1 2, Complex.norm_conj]
      have hy : ∀ a b, yEntry B a b = ‖B a b‖ ^ 2 := fun a b => by rw [yEntry, Complex.normSq_eq_norm_sq]
      rw [h21] at h2; simp only [hy]
      nlinarith [sq_nonneg (‖B 0 1‖ - ‖B 2 3‖), sq_nonneg (‖B 0 3‖ - ‖B 1 2‖)]
    have p1 := hpair_le 1
    have p3 := hpair_le (mkP4 0 3 1 2)
    have h3v : mkP4 0 3 1 2 0 = 0 ∧ mkP4 0 3 1 2 1 = 3 ∧ mkP4 0 3 1 2 2 = 1 ∧ mkP4 0 3 1 2 3 = 2 := by decide
    simp only [Equiv.Perm.coe_one, id_eq] at p1
    rw [h3v.1, h3v.2.1, h3v.2.2.1, h3v.2.2.2] at p3
    have hnn01 : 0 ≤ yEntry B 0 1 * yEntry B 2 3 := mul_nonneg (yEntry_nonneg _ _ _) (yEntry_nonneg _ _ _)
    have hnn03 : 0 ≤ yEntry B 0 3 * yEntry B 1 2 := mul_nonneg (yEntry_nonneg _ _ _) (yEntry_nonneg _ _ _)
    nlinarith [hdetE_norm, mul_nonneg hy02_nn (sub_nonneg.mpr hy13_le)]
  · -- `χ_{+,-}`: `per(02)*per(13) - |per(E)|² ≤ per(02)*per(13) ≤ per_4`!
    change (immanant D4Subgroup (repChar (mk1D 1 (-1) rfl rfl)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    rw [himm_D4 _ ![1, 1, 1, -1, -1] (by intro σ; rw [htr1D_r 1 (-1) rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, one_mul]
    have hperE_nn : 0 ≤ yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 1 2 + 2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by
      have hHerm : ∀ a b, starRingEnd ℂ (B a b) = B b a := fun a b => by
        have := congrFun (congrFun hB.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this
      have h1 : Complex.normSq (B 0 1 * B 2 3 + B 0 3 * B 2 1) =
          yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 1 2 + 2 * (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by
        have h2 : Complex.normSq (B 0 1 * B 2 3 + B 0 3 * B 2 1) =
            Complex.normSq (B 0 1 * B 2 3) + Complex.normSq (B 0 3 * B 2 1) +
            2 * (B 0 1 * B 2 3 * starRingEnd ℂ (B 0 3 * B 2 1)).re := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        simp only [h2, map_mul, hHerm]
        have hc : (B 0 1 * B 2 3 * (B 3 0 * B 1 2)).re = (B 0 1 * B 1 2 * B 2 3 * B 3 0).re := by congr 1; ring
        rw [hc]; change yEntry B 0 1 * yEntry B 2 3 + yEntry B 0 3 * yEntry B 2 1 + _ = _
        rw [yEntry_symm hB.isHermitian 2 1]
      linarith [Complex.normSq_nonneg (B 0 1 * B 2 3 + B 0 3 * B 2 1)]
    have p2 := hpair_le (mkP4 0 2 1 3)
    have h2v : mkP4 0 2 1 3 0 = 0 ∧ mkP4 0 2 1 3 1 = 2 ∧ mkP4 0 2 1 3 2 = 1 ∧ mkP4 0 2 1 3 3 = 3 := by decide
    rw [h2v.1, h2v.2.1, h2v.2.2.1, h2v.2.2.2] at p2
    linarith
  · -- `χ_{-,-}`: `det(02)*det(13) - |det(E)|² ≤ 1 ≤ per_4`!
    change (immanant D4Subgroup (repChar (mk1D (-1) (-1) rfl rfl)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    rw [himm_D4 _ ![1, 1, -1, -1, 1] (by intro σ; rw [htr1D_r (-1) (-1) rfl rfl]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, one_mul]
    have hnn := Complex.normSq_nonneg (B 0 1 * B 2 3 - B 0 3 * B 2 1)
    have hge1 := one_le_per4 hB hdiag
    have hy02_nn : 0 ≤ yEntry B 0 2 := yEntry_nonneg B 0 2
    have hy13_nn : 0 ≤ yEntry B 1 3 := yEntry_nonneg B 1 3
    have hy02_le : yEntry B 0 2 ≤ 1 := yEntry_le_one hB hdiag 0 2
    have hy13_le : yEntry B 1 3 ≤ 1 := yEntry_le_one hB hdiag 1 3
    nlinarith [hdetE_norm]
  · -- `ρ_2`: `2 (1 - y02 * y13) ≤ 2 ≤ 2 * per_4`!
    change (immanant D4Subgroup (repChar rep2D) B).re ≤ ((2 : ℕ) : ℝ) * (permanent B).re
    have htr2D : ∀ σ : D4Subgroup, repChar rep2D σ = ((![(2 : ℝ), -2, 0, 0, 0] (cD4 σ.1) : ℝ) : ℂ) := by
      intro σ
      have hZ_b : L8.all (fun a => decide ((d4Mat2Z a).trace = ![(2 : ℤ), -2, 0, 0, 0] (cD4 a))) = true := by decide
      have hZ : (d4Mat2Z σ.1).trace = ![(2 : ℤ), -2, 0, 0, 0] (cD4 σ.1) :=
        of_decide_eq_true (List.all_eq_true.mp hZ_b σ.1 ((hD4_mem σ.1).mp σ.2))
      have ht : repChar rep2D σ = (((d4Mat2Z σ.1).trace : ℤ) : ℂ) := by simp [repChar, rep2D, Matrix.trace]
      rw [ht, hZ]; generalize cD4 σ.1 = c; fin_cases c <;> norm_num
    rw [himm_D4 _ ![2, -2, 0, 0, 0] htr2D]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    have hge1 := one_le_per4 hB hdiag
    have hnn : 0 ≤ yEntry B 0 2 * yEntry B 1 3 := mul_nonneg (yEntry_nonneg _ _ _) (yEntry_nonneg _ _ _)
    linarith

/-! #### 4. Alternating Group `A_4`: Linking `CertA4.F_A4_poly_nonneg` + Continuity Perturbation -/

def A4Subgroup : Subgroup (Equiv.Perm (Fin 4)) := Equiv.Perm.sign.ker

def L_A4_V4 : List (Equiv.Perm (Fin 4)) :=
  [mkP4 0 1 2 3, mkP4 1 0 3 2, mkP4 2 3 0 1, mkP4 3 2 1 0]
private def L_A4_C1 : List (Equiv.Perm (Fin 4)) :=
  [mkP4 1 2 0 3, mkP4 2 3 1 0, mkP4 0 3 2 1, mkP4 3 0 1 2] -- Wait: check `g3 * V_4`!
-- Let's compute `g3 * V4` explicitly: `g3 = (0 1 2) = mkP4 1 2 0 3` (maps `0↦1, 1↦2, 2↦0, 3↦3`)!
-- Check `g3 * (1 0 3 2)`: `0↦1↦2, 1↦0↦1, 2↦3↦3, 3↦2↦0` = `mkP4 2 1 3 0`!
-- Check `g3 * (2 3 0 1)`: `0↦2↦0, 1↦3↦3, 2↦0↦1, 3↦1↦2` = `mkP4 0 3 1 2`!
-- Check `g3 * (3 2 1 0)`: `0↦3↦3, 1↦2↦0, 2↦1↦2, 3↦0↦1` = `mkP4 3 0 2 1`!
-- Check `g3^2 * V4` (`g3^2 = mkP4 2 0 1 3`):
--   `mkP4 2 0 1 3`, `mkP4 0 2 3 1`, `mkP4 1 3 2 0`, `mkP4 3 1 0 2`!

def L_A4_cos1 : List (Equiv.Perm (Fin 4)) :=
  [mkP4 1 2 0 3, mkP4 2 1 3 0, mkP4 0 3 1 2, mkP4 3 0 2 1]
private def L_A4_cos2 : List (Equiv.Perm (Fin 4)) :=
  [mkP4 2 0 1 3, mkP4 0 2 3 1, mkP4 1 3 2 0, mkP4 3 1 0 2]
private def L_A4_all : List (Equiv.Perm (Fin 4)) := L_A4_V4 ++ L_A4_cos1 ++ L_A4_cos2

/-- Coset classifier for `A_4 / V_4 ≃ C_3`: `0 = V_4`, `1 = (012) V_4`, `2 = (021) V_4`. -/
def a4Coset (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
  if L_A4_V4.any (fun x => decide (x = σ)) then 0
  else if L_A4_cos1.any (fun x => decide (x = σ)) then 1
  else 2

private lemma A4_mem_iff (σ : Equiv.Perm (Fin 4)) : σ ∈ A4Subgroup ↔ σ ∈ L_A4_all := by
  change Equiv.Perm.sign σ = 1 ↔ σ ∈ L_A4_all
  revert σ; decide

private lemma a4Coset_mul : ∀ a ∈ L_A4_all, ∀ b ∈ L_A4_all,
    a4Coset (a * b) = a4Coset a + a4Coset b := by
  have hb : L_A4_all.all (fun a => L_A4_all.all (fun b => decide (a4Coset (a * b) = a4Coset a + a4Coset b))) = true := by decide
  exact fun a ha b hb' => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb a ha) b hb')

/-- The non-real 1D representation `(A_4, ω_3)` (and its conjugate `ω_3²`). -/
noncomputable def repA4_w (k : Fin 3) : A4Subgroup →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun σ := (omega3 ^ ((k.val * (a4Coset σ.1).val) % 3)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  map_one' := by
    have : a4Coset 1 = 0 := by decide
    simp [this]
  map_mul' σ τ := by
    have hm := a4Coset_mul σ.1 ((A4_mem_iff σ.1).mp σ.2) τ.1 ((A4_mem_iff τ.1).mp τ.2)
    simp only [Subgroup.coe_mul, hm, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    rw [← pow_add]
    have hpow_mod : ∀ n : ℕ, omega3 ^ n = omega3 ^ (n % 3) := fun n => by
      have hdiv := Nat.div_add_mod n 3
      conv_lhs => rw [← hdiv, pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]
    rw [hpow_mod (k.val * (a4Coset σ.1 + a4Coset τ.1).val % 3), hpow_mod (_ + _)]
    congr 1
    have hfin : ((a4Coset σ.1 + a4Coset τ.1 : Fin 3).val) = ((a4Coset σ.1).val + (a4Coset τ.1).val) % 3 := rfl
    rw [hfin]
    have hk := k.isLt; have ha := (a4Coset σ.1).isLt; have hb := (a4Coset τ.1).isLt
    have hkc : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hkc with h | h | h <;> simp only [h] <;> omega

/-- Key polynomial bridge: for `N = J_4 + diag(0, S)` with `S ∈ H_3^+`,
`(permanent N - immanant A4Subgroup (repChar (repA4_w 1)) N).re = CertA4.F_A4_poly (CertA4.coordsOfS S)`! -/
lemma F_A4_poly_eq_diff {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosSemidef) :
    let N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
      if h1 : 0 < i.val then
        if h2 : 0 < j.val then 1 + S ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 1
      else 1
    (permanent N - immanant A4Subgroup (repChar (repA4_w 1)) N).re =
      CertA4.F_A4_poly (CertA4.coordsOfS S) := by
  intro N
  have hHerm : ∀ a b : Fin 3, S b a = starRingEnd ℂ (S a b) := fun a b => by
    have := congrFun (congrFun hS.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this.symm
  have hdiag_im : ∀ a : Fin 3, (S a a).im = 0 := fun a =>
    (Complex.le_def.mp (hS.diag_nonneg (i := a))).2.symm
  have hSq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h01 : S 0 1 = ⟨CertA4.coordsOfS S 3, Real.sqrt 3 * CertA4.coordsOfS S 4⟩ := by
    apply Complex.ext; · rfl
    · simp only [CertA4.coordsOfS]; field_simp [hSq3]
  have h12 : S 1 2 = ⟨CertA4.coordsOfS S 5, Real.sqrt 3 * CertA4.coordsOfS S 6⟩ := by
    apply Complex.ext; · rfl
    · simp only [CertA4.coordsOfS]; field_simp [hSq3]
  have h20 : S 2 0 = ⟨CertA4.coordsOfS S 7, Real.sqrt 3 * CertA4.coordsOfS S 8⟩ := by
    apply Complex.ext; · rfl
    · simp only [CertA4.coordsOfS]; field_simp [hSq3]
  have h00 : S 0 0 = ⟨CertA4.coordsOfS S 0, 0⟩ := Complex.ext rfl (hdiag_im 0)
  have h11 : S 1 1 = ⟨CertA4.coordsOfS S 1, 0⟩ := Complex.ext rfl (hdiag_im 1)
  have h22 : S 2 2 = ⟨CertA4.coordsOfS S 2, 0⟩ := Complex.ext rfl (hdiag_im 2)
  have h10 : S 1 0 = ⟨CertA4.coordsOfS S 3, -(Real.sqrt 3 * CertA4.coordsOfS S 4)⟩ := by
    rw [hHerm 0 1, h01]; apply Complex.ext <;> simp
  have h21 : S 2 1 = ⟨CertA4.coordsOfS S 5, -(Real.sqrt 3 * CertA4.coordsOfS S 6)⟩ := by
    rw [hHerm 1 2, h12]; apply Complex.ext <;> simp
  have h02 : S 0 2 = ⟨CertA4.coordsOfS S 7, -(Real.sqrt 3 * CertA4.coordsOfS S 8)⟩ := by
    rw [hHerm 2 0, h20]; apply Complex.ext <;> simp
  have hN0j : ∀ j : Fin 4, N 0 j = 1 := fun j => by simp [N]
  have hNi0 : ∀ i : Fin 4, N i 0 = 1 := fun i => by simp [N]
  have hN11 : N 1 1 = ⟨1 + CertA4.coordsOfS S 0, 0⟩ := by simp [N, h00]; apply Complex.ext <;> simp
  have hN22 : N 2 2 = ⟨1 + CertA4.coordsOfS S 1, 0⟩ := by simp [N, h11]; apply Complex.ext <;> simp
  have hN33 : N 3 3 = ⟨1 + CertA4.coordsOfS S 2, 0⟩ := by simp [N, h22]; apply Complex.ext <;> simp
  have hN12 : N 1 2 = ⟨1 + CertA4.coordsOfS S 3, Real.sqrt 3 * CertA4.coordsOfS S 4⟩ := by
    simp [N, h01]; apply Complex.ext <;> simp
  have hN21 : N 2 1 = ⟨1 + CertA4.coordsOfS S 3, -(Real.sqrt 3 * CertA4.coordsOfS S 4)⟩ := by
    simp [N, h10]; apply Complex.ext <;> simp
  have hN23 : N 2 3 = ⟨1 + CertA4.coordsOfS S 5, Real.sqrt 3 * CertA4.coordsOfS S 6⟩ := by
    simp [N, h12]; apply Complex.ext <;> simp
  have hN32 : N 3 2 = ⟨1 + CertA4.coordsOfS S 5, -(Real.sqrt 3 * CertA4.coordsOfS S 6)⟩ := by
    simp [N, h21]; apply Complex.ext <;> simp
  have hN31 : N 3 1 = ⟨1 + CertA4.coordsOfS S 7, Real.sqrt 3 * CertA4.coordsOfS S 8⟩ := by
    simp [N, h20]; apply Complex.ext <;> simp
  have hN13 : N 1 3 = ⟨1 + CertA4.coordsOfS S 7, -(Real.sqrt 3 * CertA4.coordsOfS S 8)⟩ := by
    simp [N, h02]; apply Complex.ext <;> simp
  have hw1 : (1 : ℂ) - omega3 = ⟨3 / 2, -(Real.sqrt 3 / 2)⟩ := by
    apply Complex.ext <;> simp [omega3]; ring
  have hw2 : (1 : ℂ) - omega3 ^ 2 = ⟨3 / 2, Real.sqrt 3 / 2⟩ := by
    rw [omega3_sq_eq_conj]; apply Complex.ext <;> simp [omega3]; ring
  have hcmul : ∀ u1 v1 u2 v2 : ℝ, (⟨u1, v1⟩ : ℂ) * ⟨u2, v2⟩ = ⟨u1 * u2 - v1 * v2, u1 * v2 + v1 * u2⟩ := by
    intro u1 v1 u2 v2; apply Complex.ext <;> simp
  -- Rewrite `permanent N - immanant A4Subgroup ...` as a sum over all 24 permutations!
  have hdiff : permanent N - immanant A4Subgroup (repChar (repA4_w 1)) N =
      ∑ σ : Equiv.Perm (Fin 4),
        (1 - if σ ∈ L_A4_all then omega3 ^ (a4Coset σ).val else 0) * ∏ i : Fin 4, N i (σ i) := by
    unfold permanent immanant
    have himm : ∑ σ : A4Subgroup, repChar (repA4_w 1) σ * ∏ i : Fin 4, N i (σ.1 i) =
        ∑ σ : Equiv.Perm (Fin 4), (if σ ∈ L_A4_all then omega3 ^ (a4Coset σ).val else 0) * ∏ i : Fin 4, N i (σ i) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter (p := fun σ : Equiv.Perm (Fin 4) => σ ∈ L_A4_all)]
      refine Finset.sum_nbij Subtype.val
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (A4_mem_iff σ.1).mp σ.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun τ hτ => ⟨⟨τ, (A4_mem_iff τ).mpr (Finset.mem_filter.mp hτ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun σ _ => by
          simp only [repChar, repA4_w, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul,
            Matrix.trace_one, smul_eq_mul, mul_one, Fin.val_one, one_mul, Fintype.card_fin, Nat.cast_one]
          rw [Nat.mod_eq_of_lt (a4Coset σ.1).isLt])
    rw [himm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro σ _; ring
  rw [hdiff, L_S4_all_univ, List.sum_toFinset _ L_S4_all_nodup]
  simp only [L_S4_all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_four]
  have hv : ∀ a b c d : Fin 4, Function.Bijective ![a, b, c, d] →
      mkP4 a b c d 0 = a ∧ mkP4 a b c d 1 = b ∧ mkP4 a b c d 2 = c ∧ mkP4 a b c d 3 = d := by
    decide
  have hmem_bool : ∀ σ : Equiv.Perm (Fin 4), (σ ∈ L_A4_all) ↔ (L_A4_all.any (fun x => decide (x = σ)) = true) := fun σ => by
    simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]
  simp_rw [hmem_bool]
  have hmem_vals :
      (L_A4_all.any (fun x => decide (x = mkP4 0 1 2 3)) = true ∧ (a4Coset (mkP4 0 1 2 3)).val = 0) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 1 0 2 3)) = false) ∧ (L_A4_all.any (fun x => decide (x = mkP4 2 1 0 3)) = false) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 3 1 2 0)) = false) ∧ (L_A4_all.any (fun x => decide (x = mkP4 0 2 1 3)) = false) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 0 3 2 1)) = false) ∧ (L_A4_all.any (fun x => decide (x = mkP4 0 1 3 2)) = false) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 1 0 3 2)) = true ∧ (a4Coset (mkP4 1 0 3 2)).val = 0) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 2 3 0 1)) = true ∧ (a4Coset (mkP4 2 3 0 1)).val = 0) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 3 2 1 0)) = true ∧ (a4Coset (mkP4 3 2 1 0)).val = 0) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 1 2 0 3)) = true ∧ (a4Coset (mkP4 1 2 0 3)).val = 1) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 2 0 1 3)) = true ∧ (a4Coset (mkP4 2 0 1 3)).val = 2) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 1 3 2 0)) = true ∧ (a4Coset (mkP4 1 3 2 0)).val = 2) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 3 0 2 1)) = true ∧ (a4Coset (mkP4 3 0 2 1)).val = 1) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 2 1 3 0)) = true ∧ (a4Coset (mkP4 2 1 3 0)).val = 1) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 3 1 0 2)) = true ∧ (a4Coset (mkP4 3 1 0 2)).val = 2) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 0 2 3 1)) = true ∧ (a4Coset (mkP4 0 2 3 1)).val = 2) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 0 3 1 2)) = true ∧ (a4Coset (mkP4 0 3 1 2)).val = 1) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 1 2 3 0)) = false) ∧ (L_A4_all.any (fun x => decide (x = mkP4 3 0 1 2)) = false) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 1 3 0 2)) = false) ∧ (L_A4_all.any (fun x => decide (x = mkP4 2 0 3 1)) = false) ∧
      (L_A4_all.any (fun x => decide (x = mkP4 2 3 1 0)) = false) ∧ (L_A4_all.any (fun x => decide (x = mkP4 3 2 0 1)) = false) := by decide
  simp only [hmem_vals, Bool.false_eq_true, ↓reduceIte, pow_zero, sub_self, zero_mul, sub_zero, one_mul, pow_one, add_zero, zero_add,
    (hv 1 0 2 3 (by decide)).1, (hv 1 0 2 3 (by decide)).2.1, (hv 1 0 2 3 (by decide)).2.2.1, (hv 1 0 2 3 (by decide)).2.2.2,
    (hv 2 1 0 3 (by decide)).1, (hv 2 1 0 3 (by decide)).2.1, (hv 2 1 0 3 (by decide)).2.2.1, (hv 2 1 0 3 (by decide)).2.2.2,
    (hv 3 1 2 0 (by decide)).1, (hv 3 1 2 0 (by decide)).2.1, (hv 3 1 2 0 (by decide)).2.2.1, (hv 3 1 2 0 (by decide)).2.2.2,
    (hv 0 2 1 3 (by decide)).1, (hv 0 2 1 3 (by decide)).2.1, (hv 0 2 1 3 (by decide)).2.2.1, (hv 0 2 1 3 (by decide)).2.2.2,
    (hv 0 3 2 1 (by decide)).1, (hv 0 3 2 1 (by decide)).2.1, (hv 0 3 2 1 (by decide)).2.2.1, (hv 0 3 2 1 (by decide)).2.2.2,
    (hv 0 1 3 2 (by decide)).1, (hv 0 1 3 2 (by decide)).2.1, (hv 0 1 3 2 (by decide)).2.2.1, (hv 0 1 3 2 (by decide)).2.2.2,
    (hv 1 2 0 3 (by decide)).1, (hv 1 2 0 3 (by decide)).2.1, (hv 1 2 0 3 (by decide)).2.2.1, (hv 1 2 0 3 (by decide)).2.2.2,
    (hv 2 0 1 3 (by decide)).1, (hv 2 0 1 3 (by decide)).2.1, (hv 2 0 1 3 (by decide)).2.2.1, (hv 2 0 1 3 (by decide)).2.2.2,
    (hv 1 3 2 0 (by decide)).1, (hv 1 3 2 0 (by decide)).2.1, (hv 1 3 2 0 (by decide)).2.2.1, (hv 1 3 2 0 (by decide)).2.2.2,
    (hv 3 0 2 1 (by decide)).1, (hv 3 0 2 1 (by decide)).2.1, (hv 3 0 2 1 (by decide)).2.2.1, (hv 3 0 2 1 (by decide)).2.2.2,
    (hv 2 1 3 0 (by decide)).1, (hv 2 1 3 0 (by decide)).2.1, (hv 2 1 3 0 (by decide)).2.2.1, (hv 2 1 3 0 (by decide)).2.2.2,
    (hv 3 1 0 2 (by decide)).1, (hv 3 1 0 2 (by decide)).2.1, (hv 3 1 0 2 (by decide)).2.2.1, (hv 3 1 0 2 (by decide)).2.2.2,
    (hv 0 2 3 1 (by decide)).1, (hv 0 2 3 1 (by decide)).2.1, (hv 0 2 3 1 (by decide)).2.2.1, (hv 0 2 3 1 (by decide)).2.2.2,
    (hv 0 3 1 2 (by decide)).1, (hv 0 3 1 2 (by decide)).2.1, (hv 0 3 1 2 (by decide)).2.2.1, (hv 0 3 1 2 (by decide)).2.2.2,
    (hv 1 2 3 0 (by decide)).1, (hv 1 2 3 0 (by decide)).2.1, (hv 1 2 3 0 (by decide)).2.2.1, (hv 1 2 3 0 (by decide)).2.2.2,
    (hv 3 0 1 2 (by decide)).1, (hv 3 0 1 2 (by decide)).2.1, (hv 3 0 1 2 (by decide)).2.2.1, (hv 3 0 1 2 (by decide)).2.2.2,
    (hv 1 3 0 2 (by decide)).1, (hv 1 3 0 2 (by decide)).2.1, (hv 1 3 0 2 (by decide)).2.2.1, (hv 1 3 0 2 (by decide)).2.2.2,
    (hv 2 0 3 1 (by decide)).1, (hv 2 0 3 1 (by decide)).2.1, (hv 2 0 3 1 (by decide)).2.2.1, (hv 2 0 3 1 (by decide)).2.2.2,
    (hv 2 3 1 0 (by decide)).1, (hv 2 3 1 0 (by decide)).2.1, (hv 2 3 1 0 (by decide)).2.2.1, (hv 2 3 1 0 (by decide)).2.2.2,
    (hv 3 2 0 1 (by decide)).1, (hv 3 2 0 1 (by decide)).2.1, (hv 3 2 0 1 (by decide)).2.2.1, (hv 3 2 0 1 (by decide)).2.2.2]
  simp only [hN0j, hNi0, one_mul, hN11, hN22, hN33, hN12, hN21, hN23, hN32, hN31, hN13,
    hw1, hw2, hcmul, Complex.add_re, Complex.one_re, Complex.one_im, mul_zero, zero_add, sub_zero,
    CertA4.F_A4_poly]
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs2]
  have hs4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
  generalize Real.sqrt 3 = s at hs2 hs3 hs4 ⊢
  generalize CertA4.coordsOfS S 0 = d0
  generalize CertA4.coordsOfS S 1 = d1
  generalize CertA4.coordsOfS S 2 = d2
  generalize CertA4.coordsOfS S 3 = a1
  generalize CertA4.coordsOfS S 4 = c1
  generalize CertA4.coordsOfS S 5 = a2
  generalize CertA4.coordsOfS S 6 = c2
  generalize CertA4.coordsOfS S 7 = a3
  generalize CertA4.coordsOfS S 8 = c3
  ring_nf
  simp only [hs2, hs4]
  ring

/-- Global `(A_4, ω_3)` theorem for ALL `4 × 4` complex Hermitian PSD matrices `A` (including `A 0 j = 0` edge cases
via exact continuity perturbation `A_ε = A + ε u uᴴ`!). -/
theorem immanant_A4_omega3_le_permanent {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (immanant A4Subgroup (repChar (repA4_w 1)) A).re ≤ (permanent A).re := by
  -- Step 1: Nonzero first-row case (`(A 0 0).re > 0` and `∀ j, A 0 j ≠ 0`) -> rescale to `J_4 + diag(0, S)`!
  have hnonzero : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, M.PosSemidef →
      0 < (M 0 0).re → (∀ j : Fin 4, M 0 j ≠ 0) →
      (immanant A4Subgroup (repChar (repA4_w 1)) M).re ≤ (permanent M).re := by
    intro M hM hM00_pos hM0_ne
    have hM00_im : (M 0 0).im = 0 := (Complex.le_def.mp (hM.diag_nonneg (i := 0))).2.symm
    have hM00_eq : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl hM00_im
    have hM00_ne : M 0 0 ≠ 0 := by rw [hM00_eq]; exact_mod_cast hM00_pos.ne'
    let d : Fin 4 → ℂ := fun j => if j = 0 then (Real.sqrt (M 0 0).re : ℂ)⁻¹ else (Real.sqrt (M 0 0).re : ℂ) / M 0 j
    let N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (star d) * M * Matrix.diagonal d
    have hd_ne : ∀ j : Fin 4, d j ≠ 0 := by
      intro j
      have hsq_ne : (Real.sqrt (M 0 0).re : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hM00_pos).ne'
      by_cases hj : j = 0
      · simp [d, hj, hsq_ne]
      · simp [d, hj, hsq_ne, hM0_ne j]
    have hN_psd : N.PosSemidef := by
      have hdiag_h : (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Pi.star_apply, RCLike.star_def]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [show N = (Matrix.diagonal d)ᴴ * M * Matrix.diagonal d by rw [hdiag_h]]
      exact hM.conjTranspose_mul_mul_same (Matrix.diagonal d)
    have hN_row0 : ∀ j : Fin 4, N 0 j = 1 := by
      intro j
      simp only [N, Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def, d, ↓reduceIte,
        map_inv₀, Complex.conj_ofReal]
      have hsq_ne : (Real.sqrt (M 0 0).re : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hM00_pos).ne'
      have hsq2 : (Real.sqrt (M 0 0).re : ℂ) * (Real.sqrt (M 0 0).re : ℂ) = M 0 0 := by
        rw [hM00_eq]; norm_cast; exact Real.mul_self_sqrt (le_of_lt hM00_pos)
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte]
        calc (Real.sqrt (M 0 0).re : ℂ)⁻¹ * M 0 0 * (Real.sqrt (M 0 0).re : ℂ)⁻¹
            = (Real.sqrt (M 0 0).re : ℂ)⁻¹ * ((Real.sqrt (M 0 0).re : ℂ) * (Real.sqrt (M 0 0).re : ℂ)) * (Real.sqrt (M 0 0).re : ℂ)⁻¹ := by rw [hsq2]
          _ = 1 := by field_simp [hsq_ne]
      · simp only [hj, ↓reduceIte]; field_simp [hsq_ne, hM0_ne j]
    have hN_col0 : ∀ i : Fin 4, N i 0 = 1 := fun i => by
      have h := congrFun (congrFun hN_psd.isHermitian.eq i) 0
      simp only [Matrix.conjTranspose_apply] at h
      rw [← h, hN_row0 i, star_one]
    let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => N i.succ j.succ - 1
    have hS_psd : S.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext i j
        have h := congrFun (congrFun hN_psd.isHermitian.eq i.succ) j.succ
        simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_one] at h ⊢
        rw [h]
      · intro v
        let w : Fin 4 → ℂ := ![-(v 0 + v 1 + v 2), v 0, v 1, v 2]
        have hquad : star w ⬝ᵥ N *ᵥ w = star v ⬝ᵥ S *ᵥ v := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three,
            Pi.star_apply, w, S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hN_row0, hN_col0, Fin.succ_zero_eq_one]
          have h1 : (1 : Fin 3).succ = 2 := rfl
          have h2 : (2 : Fin 3).succ = 3 := rfl
          simp only [h1, h2, star_neg, star_add]
          ring
        rw [← hquad]
        exact Matrix.posSemidef_iff_dotProduct_mulVec.mp hN_psd |>.2 w
    have hN_eq : N = Matrix.of fun i j : Fin 4 =>
        if h1 : 0 < i.val then
          if h2 : 0 < j.val then 1 + S ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ else 1
        else 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
      · simp [hN_row0]
      · simp [hN_col0]
      · simp only [Matrix.of_apply, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, S]
        have hi' : (⟨i'.val, i'.isLt⟩ : Fin 3) = i' := rfl
        have hj' : (⟨j'.val, j'.isLt⟩ : Fin 3) = j' := rfl
        rw [hi', hj']; ring
    have hF_nn : 0 ≤ (permanent N - immanant A4Subgroup (repChar (repA4_w 1)) N).re := by
      rw [hN_eq, F_A4_poly_eq_diff hS_psd]
      exact CertA4.F_A4_poly_nonneg hS_psd
    -- Scale back from `N = Dᴴ M D` to `M`!
    have hprod_pos : 0 < ∏ i : Fin 4, Complex.normSq (d i) :=
      Finset.prod_pos fun i _ => Complex.normSq_pos.mpr (hd_ne i)
    have hprodC : (∏ i : Fin 4, star (d i) * d i) = ((∏ i : Fin 4, Complex.normSq (d i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; apply Finset.prod_congr rfl; intro i _
      simp only [RCLike.star_def]; rw [mul_comm, Complex.mul_conj]
    have hN_per : permanent N = ((∏ i : Fin 4, Complex.normSq (d i) : ℝ) : ℂ) * permanent M := by
      rw [← hprodC]; exact permanent_diag_conj d M
    have hN_imm : immanant A4Subgroup (repChar (repA4_w 1)) N =
        ((∏ i : Fin 4, Complex.normSq (d i) : ℝ) : ℂ) * immanant A4Subgroup (repChar (repA4_w 1)) M := by
      rw [← hprodC]; exact immanant_diag_conj A4Subgroup _ d M
    rw [hN_per, hN_imm, ← mul_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re] at hF_nn
    have := nonneg_of_mul_nonneg_right hF_nn hprod_pos
    linarith
  -- Step 2: Perturb `A_ε = A + ε • (uᴴ u)` so `(A_ε 0 0).re > 0` and `∀ j, A_ε 0 j ≠ 0` for ALL `ε > 0`,
  -- then take `ε → 0⁺` via continuity!
  let u : Fin 4 → ℂ := fun j => if j = 0 then 1 else if 0 ≤ (A 0 j).re then 1 else -1
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => star (u i) * u j
  have hP_psd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; simp [P, Matrix.conjTranspose_apply, mul_comm]
    · intro x
      have hq : star x ⬝ᵥ P *ᵥ x = ((Complex.normSq (∑ j : Fin 4, u j * x j) : ℝ) : ℂ) := by
        rw [← Complex.mul_conj, mul_comm, map_sum]
        simp only [dotProduct, Matrix.mulVec, P, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, map_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        simp only [Pi.star_apply, RCLike.star_def]; ring
      rw [hq]; exact_mod_cast Complex.normSq_nonneg _
  let Aeps (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := A + ((ε : ℝ) : ℂ) • P
  let f (ε : ℝ) : ℝ := (permanent (Aeps ε) - immanant A4Subgroup (repChar (repA4_w 1)) (Aeps ε)).re
  have hf_pos : ∀ ε : ℝ, 0 < ε → 0 ≤ f ε := by
    intro ε hε
    have hAe_psd : (Aeps ε).PosSemidef := by
      refine hA.add ?_
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, ?_⟩
      · ext i j
        have h := congrFun (congrFun hP_psd.isHermitian.eq i) j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
          RCLike.star_def, Complex.conj_ofReal] at h ⊢
        rw [h, mul_comm]
      · intro x
        have hq : star x ⬝ᵥ (((ε : ℝ) : ℂ) • P) *ᵥ x = ((ε : ℝ) : ℂ) * (star x ⬝ᵥ P *ᵥ x) := by
          simp [Matrix.smul_mulVec, dotProduct_smul]
        rw [hq]
        have hpx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 x
        rw [Complex.le_def] at hpx ⊢
        simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hpx ⊢
        exact ⟨mul_nonneg (le_of_lt hε) hpx.1, by rw [← hpx.2, mul_zero]⟩
    have h00_pos : 0 < (Aeps ε 0 0).re := by
      have hA00 : 0 ≤ (A 0 0).re := by simpa using (Complex.le_def.mp (hA.diag_nonneg (i := 0))).1
      simp only [Aeps, P, u, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, ↓reduceIte,
        star_one, mul_one, smul_eq_mul, Complex.add_re, Complex.ofReal_re]
      linarith
    have h0j_ne : ∀ j : Fin 4, Aeps ε 0 j ≠ 0 := by
      intro j hj
      have hre := congrArg Complex.re hj
      simp only [Aeps, P, u, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, ↓reduceIte,
        star_one, one_mul, smul_eq_mul, Complex.add_re, Complex.zero_re] at hre
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte, mul_one, Complex.ofReal_re] at hre
        have hA00 : 0 ≤ (A 0 0).re := by simpa using (Complex.le_def.mp (hA.diag_nonneg (i := 0))).1
        linarith
      · simp only [hj0, ↓reduceIte] at hre
        split_ifs at hre with hge
        · simp only [mul_one, Complex.ofReal_re] at hre; linarith
        · simp only [mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re] at hre; linarith
    have hle := hnonzero (Aeps ε) hAe_psd h00_pos h0j_ne
    simp only [f, Complex.sub_re]; linarith
  have hf_cont : Continuous f := by
    have hent : ∀ i j : Fin 4, Continuous (fun ε : ℝ => Aeps ε i j) := fun i j => by
      simp only [Aeps, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hper_c : Continuous (fun ε : ℝ => permanent (Aeps ε)) := by
      unfold permanent
      fun_prop
    have himm_c : Continuous (fun ε : ℝ => immanant A4Subgroup (repChar (repA4_w 1)) (Aeps ε)) := by
      unfold immanant
      fun_prop
    exact Complex.continuous_re.comp (hper_c.sub himm_c)
  have hf0 : 0 ≤ f 0 := by
    have hseq : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hf_cont.tendsto 0).comp h0
    exact ge_of_tendsto' hseq fun n => hf_pos _ (by positivity)
  have hAe0 : Aeps 0 = A := by ext i j; simp [Aeps]
  simp only [f, hAe0, Complex.sub_re] at hf0
  linarith

/-- ALL irreducible representations of `A_4` satisfy Lieb's inequality! -/
theorem A4_irred_corr
    {d : ℕ} (ρ : A4Subgroup →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {B : Matrix (Fin 4) (Fin 4) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant A4Subgroup (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  -- 4 irreps of `A_4`: `1`, `ω_3`, `ω_3²`, and 3D `repS4_31|_A4`!
  let incA4 : A4Subgroup →* (⊤ : Subgroup (Equiv.Perm (Fin 4))) :=
    { toFun := fun σ => ⟨σ.1, Subgroup.mem_top _⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let rep3 : A4Subgroup →* Matrix (Fin 3) (Fin 3) ℂ := repS4_31.comp incA4
  let degs : Fin 4 → ℕ := ![1, 1, 1, 3]
  let reps : ∀ i : Fin 4, A4Subgroup →* Matrix (Fin (degs i)) (Fin (degs i)) ℂ :=
    fun i => match i with
      | 0 => repA4_w 0
      | 1 => repA4_w 1
      | 2 => repA4_w 2
      | 3 => rep3
  -- 4 conjugacy classes of `A_4`: `{1}` (1), `V4 \ {1}` (3), `cos1` (4), `cos2` (4)
  let cA4 (σ : Equiv.Perm (Fin 4)) : Fin 4 :=
    if σ = mkP4 0 1 2 3 then 0
    else if L_A4_V4.any (fun x => decide (x = σ)) then 1
    else if L_A4_cos1.any (fun x => decide (x = σ)) then 2
    else 3
  have hparseval : ∀ f : A4Subgroup → ℂ, (∀ g h, f (g * h * g⁻¹) = f h) →
      ∑ i : Fin 4, Complex.normSq (charInner f (repChar (reps i))) =
        (Fintype.card A4Subgroup : ℝ)⁻¹ * ∑ g, Complex.normSq (f g) := by
    intro f hcf
    let repE : Fin 4 → Equiv.Perm (Fin 4) := ![mkP4 0 1 2 3, mkP4 1 0 3 2, mkP4 1 2 0 3, mkP4 2 0 1 3]
    have hrep_mem : ∀ c : Fin 4, repE c ∈ A4Subgroup := fun c => (A4_mem_iff _).mpr (by revert c; decide)
    have hconj_b : L_A4_all.all (fun σ => L_A4_all.any (fun g => decide (g * repE (cA4 σ) * g⁻¹ = σ))) = true := by decide
    have hconj : ∀ σ ∈ L_A4_all, ∃ g ∈ L_A4_all, g * repE (cA4 σ) * g⁻¹ = σ := fun σ hσ => by
      obtain ⟨g, hg, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hconj_b σ hσ)
      exact ⟨g, hg, of_decide_eq_true hEq⟩
    have hf_const : ∀ σ : A4Subgroup, f σ = f ⟨repE (cA4 σ.1), hrep_mem (cA4 σ.1)⟩ := by
      intro σ
      obtain ⟨g, hgL, hg⟩ := hconj σ.1 ((A4_mem_iff σ.1).mp σ.2)
      have h1 := hcf ⟨g, (A4_mem_iff g).mpr hgL⟩ ⟨repE (cA4 σ.1), hrep_mem (cA4 σ.1)⟩
      have hEq : (⟨g, (A4_mem_iff g).mpr hgL⟩ : A4Subgroup) * ⟨repE (cA4 σ.1), hrep_mem (cA4 σ.1)⟩ *
          (⟨g, (A4_mem_iff g).mpr hgL⟩)⁻¹ = σ := Subtype.ext hg
      rw [hEq] at h1; exact h1
    have hcard : Fintype.card A4Subgroup = 12 := by
      have h1 : Fintype.card A4Subgroup = L_A4_all.toFinset.card :=
        Finset.card_nbij Subtype.val
          (fun σ _ => List.mem_toFinset.mpr ((A4_mem_iff σ.1).mp σ.2))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun τ hτ => ⟨⟨τ, (A4_mem_iff τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
      rw [h1]; decide
    have hsum12 : ∀ F : A4Subgroup → ℂ, (∀ σ, F σ = F ⟨repE (cA4 σ.1), hrep_mem (cA4 σ.1)⟩) →
        ∑ σ : A4Subgroup, F σ =
          F ⟨repE 0, hrep_mem 0⟩ + 3 * F ⟨repE 1, hrep_mem 1⟩ +
          4 * F ⟨repE 2, hrep_mem 2⟩ + 4 * F ⟨repE 3, hrep_mem 3⟩ := by
      intro F hF
      have hbij : ∑ σ : A4Subgroup, F σ = ∑ σ ∈ L_A4_all.toFinset, F ⟨repE (cA4 σ), hrep_mem (cA4 σ)⟩ :=
        Finset.sum_nbij Subtype.val
          (fun σ _ => List.mem_toFinset.mpr ((A4_mem_iff σ.1).mp σ.2))
          (fun _ _ _ _ h => Subtype.ext h)
          (fun τ hτ => ⟨⟨τ, (A4_mem_iff τ).mpr (List.mem_toFinset.mp hτ)⟩, Finset.mem_univ _, rfl⟩)
          (fun σ _ => hF σ)
      rw [hbij, List.sum_toFinset _ (by decide : L_A4_all.Nodup)]
      simp only [L_A4_all, L_A4_V4, L_A4_cos1, L_A4_cos2, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hcv :
          cA4 (mkP4 0 1 2 3) = 0 ∧ cA4 (mkP4 1 0 3 2) = 1 ∧ cA4 (mkP4 2 3 0 1) = 1 ∧ cA4 (mkP4 3 2 1 0) = 1 ∧
          cA4 (mkP4 1 2 0 3) = 2 ∧ cA4 (mkP4 2 1 3 0) = 2 ∧ cA4 (mkP4 0 3 1 2) = 2 ∧ cA4 (mkP4 3 0 2 1) = 2 ∧
          cA4 (mkP4 2 0 1 3) = 3 ∧ cA4 (mkP4 0 2 3 1) = 3 ∧ cA4 (mkP4 1 3 2 0) = 3 ∧ cA4 (mkP4 3 1 0 2) = 3 := by decide
      simp only [hcv]; ring
    let z : Fin 4 → ℂ := fun c => f ⟨repE c, hrep_mem c⟩
    have hsumR : ∑ g : A4Subgroup, Complex.normSq (f g) =
        Complex.normSq (z 0) + 3 * Complex.normSq (z 1) + 4 * Complex.normSq (z 2) + 4 * Complex.normSq (z 3) := by
      have hC := hsum12 (fun g => ((Complex.normSq (f g) : ℝ) : ℂ)) (fun σ => by rw [hf_const σ])
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hre
    have hinner : ∀ (i : Fin 4) (w : Fin 4 → ℂ),
        (∀ σ, repChar (reps i) σ = w (cA4 σ.1)) →
        charInner f (repChar (reps i)) =
          (((12 : ℝ)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (w 0) * z 0 + 3 * starRingEnd ℂ (w 1) * z 1 +
            4 * starRingEnd ℂ (w 2) * z 2 + 4 * starRingEnd ℂ (w 3) * z 3) := by
      intro i w hw
      unfold charInner; rw [hcard]
      have hinv12 : ((12 : ℕ) : ℂ)⁻¹ = (((12 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv12]; congr 1
      have hct_rep : ∀ c : Fin 4, cA4 (repE c) = c := by decide
      rw [hsum12 (fun σ => f σ * starRingEnd ℂ (repChar (reps i) σ)) (fun σ => by
        rw [hf_const σ, hw σ, hw ⟨repE (cA4 σ.1), hrep_mem (cA4 σ.1)⟩, hct_rep])]
      simp only [hw, hct_rep]; dsimp [z]; ring
    have hw_char : ∀ k : Fin 3, ∀ σ : A4Subgroup,
        repChar (repA4_w k) σ = ![1, 1, omega3 ^ k.val, omega3 ^ ((2 * k.val) % 3)] (cA4 σ.1) := by
      intro k σ
      simp only [repChar, repA4_w, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, mul_one, Fintype.card_fin, Nat.cast_one]
      have hrel : ∀ a ∈ L_A4_all, (cA4 a = 0 ∧ a4Coset a = 0) ∨ (cA4 a = 1 ∧ a4Coset a = 0) ∨
          (cA4 a = 2 ∧ a4Coset a = 1) ∨ (cA4 a = 3 ∧ a4Coset a = 2) := by decide
      rcases hrel σ.1 ((A4_mem_iff σ.1).mp σ.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2, Nat.mod_eq_of_lt k.isLt]
      · simp [h1, h2, mul_comm k.val 2]
    have hi0 := hinner 0 ![1, 1, 1, 1] (by intro σ; change repChar (repA4_w 0) σ = _; simpa using hw_char 0 σ)
    have hi1 := hinner 1 ![1, 1, omega3, omega3 ^ 2] (by intro σ; change repChar (repA4_w 1) σ = _; simpa using hw_char 1 σ)
    have hi2 := hinner 2 ![1, 1, omega3 ^ 2, omega3] (by intro σ; change repChar (repA4_w 2) σ = _; simpa using hw_char 2 σ)
    have hi3 := hinner 3 ![3, -1, 0, 0] (by
      intro σ
      change repChar repS4_31 ⟨σ.1, Subgroup.mem_top _⟩ = _
      rw [repChar_S4_31]
      have hrel : ∀ a ∈ L_A4_all, (cA4 a = 0 ∧ ctype4 a = 0) ∨ (cA4 a = 1 ∧ ctype4 a = 2) ∨
          (cA4 a = 2 ∧ ctype4 a = 3) ∨ (cA4 a = 3 ∧ ctype4 a = 3) := by decide
      rcases hrel σ.1 ((A4_mem_iff σ.1).mp σ.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
    rw [Fin.sum_univ_four, hi0, hi1, hi2, hi3, hcard, hsumR]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      omega3_sq_eq_conj, starRingEnd_self_apply, Complex.normSq_mul, Complex.normSq_ofReal]
    simp only [omega3, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    ring_nf
    simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  obtain ⟨i, hi⟩ := irredChar_mem_of_parseval degs reps hparseval ρ hρ
  have hd_eq : d = degs i := by
    have h1 := congrFun hi 1; rw [repChar_one, repChar_one] at h1; exact_mod_cast h1
  rw [hi, hd_eq]
  have hfive := S4_five_immanants_le_per4 hB hdiag
  fin_cases i
  · -- `1_{A_4}`: index-2 average of `[4]` and `[1^4]` in `S_4`!
    change (immanant A4Subgroup (repChar (repA4_w 0)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    have havg := immanant_index_two_avg (show A4Subgroup ≤ (⊤ : Subgroup (Equiv.Perm (Fin 4))) from le_top)
      (repChar (repA4_w 0)) (repChar repS4_4) (repChar repS4_1111)
      (fun σ => by
        have hmem := (A4_mem_iff σ.1).mp σ.2
        rw [repChar_S4_1111]
        have hct : ∀ a ∈ L_A4_all, ctype4 a = 0 ∨ ctype4 a = 2 ∨ ctype4 a = 3 := by decide
        have htr4 : repChar repS4_4 ⟨σ.1, Subgroup.mem_top _⟩ = 1 := by simp [repChar, repS4_4, Matrix.trace_one]
        have htr0 : repChar (repA4_w 0) σ = 1 := by simp [repChar, repA4_w, Matrix.trace_one]
        rw [htr4, htr0]
        rcases hct σ.1 hmem with h | h | h <;> (rw [h]; norm_num))
      (fun τ hnot => by
        rw [repChar_S4_1111]
        have htr4 : repChar repS4_4 τ = 1 := by simp [repChar, repS4_4, Matrix.trace_one]
        have hnotL : τ.1 ∉ L_A4_all := fun hm => hnot ((A4_mem_iff τ.1).mpr hm)
        have hct : ∀ a : Equiv.Perm (Fin 4), a ∉ L_A4_all → ctype4 a = 1 ∨ ctype4 a = 4 := by decide
        rw [htr4]
        rcases hct τ.1 hnotL with h | h <;> (rw [h]; norm_num)) B
    have hre := congrArg Complex.re havg
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.add_re] at hre
    simp only [Nat.cast_one, one_mul]
    linarith [hfive.1, hfive.2.1]
  · -- `(A_4, ω_3)`: our certified Gram-cone SOS theorem!
    change (immanant A4Subgroup (repChar (repA4_w 1)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    simp only [Nat.cast_one, one_mul]
    exact immanant_A4_omega3_le_permanent hB
  · -- `(A_4, ω_3²)`: conjugate `A_4` by `g = swap 1 2` (flips `cos1 ↔ cos2`, turning `ω_3²` into `ω_3`!)
    change (immanant A4Subgroup (repChar (repA4_w 2)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    simp only [Nat.cast_one, one_mul]
    let g : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hgA4 : ∀ a ∈ L_A4_all, g * a * g⁻¹ ∈ L_A4_all := by decide
    have hgA4' : ∀ a ∈ L_A4_all, g⁻¹ * a * g ∈ L_A4_all := by decide
    let eA4 : A4Subgroup ≃ A4Subgroup :=
      { toFun := fun σ => ⟨g * σ.1 * g⁻¹, (A4_mem_iff _).mpr (hgA4 σ.1 ((A4_mem_iff σ.1).mp σ.2))⟩
        invFun := fun σ => ⟨g⁻¹ * σ.1 * g, (A4_mem_iff _).mpr (hgA4' σ.1 ((A4_mem_iff σ.1).mp σ.2))⟩
        left_inv := fun σ => by ext; simp [mul_assoc]
        right_inv := fun σ => by ext; simp [mul_assoc] }
    have himm_conj : immanant A4Subgroup (repChar (repA4_w 2)) B =
        immanant A4Subgroup (repChar (repA4_w 1)) (B.submatrix g g) := by
      unfold immanant
      refine (Fintype.sum_equiv eA4 _ _ (fun σ => ?_)).symm
      have hflip : ∀ a ∈ L_A4_all, (2 * (a4Coset (g * a * g⁻¹)).val) % 3 = (a4Coset a).val := by decide
      have hch : repChar (repA4_w 1) σ = repChar (repA4_w 2) (eA4 σ) := by
        simp only [repChar, repA4_w, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul, Matrix.trace_one,
          smul_eq_mul, mul_one, Fin.val_one, Fin.val_two, one_mul, Fintype.card_fin, Nat.cast_one, eA4, Equiv.coe_fn_mk]
        rw [hflip σ.1 ((A4_mem_iff σ.1).mp σ.2), Nat.mod_eq_of_lt (a4Coset σ.1).isLt]
      have hprod : ∏ i : Fin 4, (B.submatrix g g) i (σ.1 i) = ∏ j : Fin 4, B j ((eA4 σ).1 j) := by
        refine Fintype.prod_equiv g _ _ (fun i => ?_)
        simp [eA4, Matrix.submatrix_apply]
      rw [hch, hprod]
    rw [himm_conj, ← permanent_submatrix_perm g B]
    exact immanant_A4_omega3_le_permanent (hB.submatrix g)
  · -- 3D `ρ_3` of `A_4`: index-2 average of `[3, 1]` and `[2, 1, 1]` in `S_4`!
    change (immanant A4Subgroup (repChar rep3) B).re ≤ ((3 : ℕ) : ℝ) * (permanent B).re
    have havg := immanant_index_two_avg (show A4Subgroup ≤ (⊤ : Subgroup (Equiv.Perm (Fin 4))) from le_top)
      (repChar rep3) (repChar repS4_31) (repChar repS4_211)
      (fun σ => by
        have hmem := (A4_mem_iff σ.1).mp σ.2
        change repChar repS4_31 ⟨σ.1, Subgroup.mem_top _⟩ + repChar repS4_211 ⟨σ.1, Subgroup.mem_top _⟩ =
          2 * repChar repS4_31 ⟨σ.1, Subgroup.mem_top _⟩
        rw [repChar_S4_31, repChar_S4_211]
        have hct : ∀ a ∈ L_A4_all, ctype4 a = 0 ∨ ctype4 a = 2 ∨ ctype4 a = 3 := by decide
        rcases hct σ.1 hmem with h | h | h <;> (rw [h]; norm_num))
      (fun τ hnot => by
        rw [repChar_S4_31, repChar_S4_211]
        have hnotL : τ.1 ∉ L_A4_all := fun hm => hnot ((A4_mem_iff τ.1).mpr hm)
        have hct : ∀ a : Equiv.Perm (Fin 4), a ∉ L_A4_all → ctype4 a = 1 ∨ ctype4 a = 4 := by decide
        rcases hct τ.1 hnotL with h | h <;> (rw [h]; norm_num)) B
    have hre := congrArg Complex.re havg
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.add_re] at hre
    simp only [Nat.cast_ofNat]
    linarith [hfive.2.2.1, hfive.2.2.2.1]

/-! #### 5. Complete Subgroup Classification of `S_4` & Order-4 Master Theorem -/

/-- Elementary complete classification of ALL subgroups `H ≤ S_4` up to conjugation:
1. `H` fixes a point `k : Fin 4` (reduces to Order 3)
2. `H` is conjugate into `S_2 × S_2` (preserves a `(2, 2)` partition)
3. `H` is conjugate to one of the 5 transitive subgroups `V_4, C_4, D_4, A_4, S_4`! -/
lemma classify_subgroup_S4 (H : Subgroup (Equiv.Perm (Fin 4))) :
    (∃ k : Fin 4, ∀ σ ∈ H, σ k = k) ∨
    (∃ g : Equiv.Perm (Fin 4), ∀ σ ∈ H, (g * σ * g⁻¹) 0 < 2 ∧ (g * σ * g⁻¹) 1 < 2) ∨
    (∃ g : Equiv.Perm (Fin 4), H.map (MulAut.conj g).toMonoidHom = V4Subgroup ∨
      H.map (MulAut.conj g).toMonoidHom = C4Subgroup ∨
      H.map (MulAut.conj g).toMonoidHom = D4Subgroup ∨
      H.map (MulAut.conj g).toMonoidHom = A4Subgroup ∨
      H.map (MulAut.conj g).toMonoidHom = ⊤) := by
  by_cases hfix : ∃ k : Fin 4, ∀ σ ∈ H, σ k = k
  · exact Or.inl hfix
  by_cases h22 : ∃ g : Equiv.Perm (Fin 4), ∀ σ ∈ H, (g * σ * g⁻¹) 0 < 2 ∧ (g * σ * g⁻¹) 1 < 2
  · exact Or.inr (Or.inl h22)
  right; right
  -- `H` fixes no point and preserves no `(2, 2)` partition -> `H` MUST be transitive on `Fin 4`!
  have htrans : ∀ a b : Fin 4, ∃ σ ∈ H, σ a = b := by
    -- Look at the orbit `O := {x | ∃ σ ∈ H, σ 0 = x}` of `0`:
    let O : Finset (Fin 4) := Finset.univ.filter (fun x => ∃ σ ∈ H, σ 0 = x)
    have h0_mem : (0 : Fin 4) ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, Subgroup.one_mem _, rfl⟩⟩
    have hO_inv : ∀ σ ∈ H, ∀ x ∈ O, σ x ∈ O := by
      intro σ hσ x hx
      obtain ⟨τ, hτ, rfl⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ * τ, Subgroup.mul_mem _ hσ hτ, rfl⟩⟩
    have hcard_le : O.card ≤ 4 := Finset.card_le_univ O
    have hcard_ne1 : O.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have h0a : (0 : Fin 4) = a := Finset.mem_singleton.mp (ha ▸ h0_mem)
      subst h0a
      apply hfix; refine ⟨0, fun σ hσ => ?_⟩
      have := hO_inv σ hσ 0 h0_mem; rw [ha] at this; simpa using this
    have hcard_ne3 : O.card ≠ 3 := by
      intro h3
      have hex : ∃ k : Fin 4, k ∉ O := by
        by_contra hall; push Not at hall
        have : O = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ, Fintype.card_fin] at h3; omega
      obtain ⟨k, hk⟩ := hex
      apply hfix; refine ⟨k, fun σ hσ => ?_⟩
      by_contra hne
      have hmem : σ k ∈ O := by
        have hcomp : (Finset.univ \ O).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3]
        by_contra hnot
        have hk1 : k ∈ Finset.univ \ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩
        have hk2 : σ k ∈ Finset.univ \ O := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        have hcard2 : 2 ≤ (Finset.univ \ O).card := by
          have := Finset.card_le_card (Finset.insert_subset hk1 (Finset.singleton_subset_iff.mpr hk2))
          rw [Finset.card_pair (Ne.symm hne)] at this; exact this
        omega
      have hback := hO_inv σ⁻¹ (Subgroup.inv_mem _ hσ) (σ k) hmem
      simp at hback; exact hk hback
    have hcard_ne2 : O.card ≠ 2 := by
      intro h2
      obtain ⟨x, y, hxy, hOxy⟩ := Finset.card_eq_two.mp h2
      have hex_g_all : ∀ a b : Fin 4, a ≠ b → ∃ g ∈ L_S4_all, g a < 2 ∧ g b < 2 := by decide
      obtain ⟨g, _, hgx, hgy⟩ := hex_g_all x y hxy
      apply h22; refine ⟨g, fun σ hσ => ?_⟩
      have hmem : ∀ z : Fin 4, z < 2 → g⁻¹ z ∈ O := by
        intro z hz
        have himg : ∀ w : Fin 4, g w < 2 → w = x ∨ w = y := by
          intro w hw
          have hne : g x ≠ g y := fun h => hxy (g.injective h)
          have hcase : g w = g x ∨ g w = g y := by omega
          rcases hcase with h | h
          · left; exact g.injective h
          · right; exact g.injective h
        rcases himg (g⁻¹ z) (by simpa using hz) with heq | heq <;> rw [heq, hOxy] <;> simp
      have h0O := hmem 0 (by decide)
      have h1O := hmem 1 (by decide)
      have h0' := hO_inv σ hσ (g⁻¹ 0) h0O
      have h1' := hO_inv σ hσ (g⁻¹ 1) h1O
      rw [hOxy] at h0' h1'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0' h1'
      exact ⟨by rcases h0' with h | h <;> (change g (σ (g⁻¹ 0)) < 2; rw [h]; assumption),
             by rcases h1' with h | h <;> (change g (σ (g⁻¹ 1)) < 2; rw [h]; assumption)⟩
    have hcard4 : O.card = 4 := by
      have hpos : 0 < O.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      omega
    have hO_univ : O = Finset.univ := Finset.eq_univ_of_card O (by simp [hcard4])
    intro a b
    have ha := (Finset.mem_filter.mp (hO_univ ▸ Finset.mem_univ a)).2
    have hb := (Finset.mem_filter.mp (hO_univ ▸ Finset.mem_univ b)).2
    obtain ⟨σa, hσa, rfl⟩ := ha
    obtain ⟨σb, hσb, rfl⟩ := hb
    exact ⟨σb * σa⁻¹, Subgroup.mul_mem _ hσb (Subgroup.inv_mem _ hσa), by simp⟩
  have hmem_S4 : ∀ σ : Equiv.Perm (Fin 4), σ ∈ L_S4_all :=
    fun σ => List.mem_toFinset.mp (L_S4_all_univ ▸ Finset.mem_univ σ)
  have hctype4_conj : ∀ a b : Equiv.Perm (Fin 4), ctype4 (b * a * b⁻¹) = ctype4 a := by
    intro a b
    unfold ctype4
    have hfix_eq : (Finset.univ.filter (fun x : Fin 4 => (b * a * b⁻¹) x = x)).card =
        (Finset.univ.filter (fun x : Fin 4 => a x = x)).card :=
      Finset.card_nbij (fun x => b⁻¹ x)
        (fun x hx => by
          have h := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply b.injective; simpa [Equiv.Perm.mul_apply] using h)
        (fun _ _ _ _ h => b⁻¹.injective h)
        (fun y hy => ⟨b y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hy).2
          simp [Equiv.Perm.mul_apply, h]⟩, by simp⟩)
    have hsq_iff : ((b * a * b⁻¹) * (b * a * b⁻¹) = 1) ↔ (a * a = 1) := by
      have hmul : (b * a * b⁻¹) * (b * a * b⁻¹) = b * (a * a) * b⁻¹ := by group
      rw [hmul]
      constructor
      · intro h; calc a * a = b⁻¹ * (b * (a * a) * b⁻¹) * b := by group
          _ = b⁻¹ * 1 * b := by rw [h]
          _ = 1 := by group
      · intro h; rw [h]; group
    rw [hfix_eq]; simp only [hsq_iff]
  -- Case 3a: `H` contains a 3-cycle -> `A_4 ≤ H` -> `H = A_4` or `H = ⊤`!
  by_cases h3 : ∃ c ∈ H, ctype4 c = 3
  · refine ⟨1, ?_⟩
    have hmap1 : H.map (MulAut.conj (1 : Equiv.Perm (Fin 4))).toMonoidHom = H := by
      ext x; simp [Subgroup.mem_map]
    rw [hmap1]
    obtain ⟨c, hcH, hc3⟩ := h3
    let L3c : List (Equiv.Perm (Fin 4)) := L_A4_cos1 ++ L_A4_cos2
    have h3_iff : ∀ a ∈ L_S4_all, ctype4 a = 3 ↔ a ∈ L3c := by decide
    -- Conjugate `c` by transitive elements of `H` to get 3-cycles fixing all 4 points -> all 8 3-cycles in `H`!
    have hall3 : ∀ τ : Equiv.Perm (Fin 4), ctype4 τ = 3 → τ ∈ H := by
      have hex_fix_all : ∀ a ∈ L3c, ∃ x : Fin 4, a x = x := by decide
      obtain ⟨x0, hx0⟩ := hex_fix_all c ((h3_iff c (hmem_S4 c)).mp hc3)
      intro τ hτ3
      obtain ⟨x1, hx1⟩ := hex_fix_all τ ((h3_iff τ (hmem_S4 τ)).mp hτ3)
      obtain ⟨g, hgH, hgx⟩ := htrans x0 x1
      let c' := g * c * g⁻¹
      have hc'H : c' ∈ H := Subgroup.mul_mem _ (Subgroup.mul_mem _ hgH hcH) (Subgroup.inv_mem _ hgH)
      have hc'3 : ctype4 c' = 3 ∧ c' x1 = x1 := by
        exact ⟨by rw [hctype4_conj, hc3], by simp [c', ← hgx, hx0]⟩
      have hEq_or_inv_b : L3c.all (fun a => L3c.all (fun b => (List.finRange 4).all (fun x =>
          !(decide (a x = x) && decide (b x = x)) || decide (b = a ∨ b = a⁻¹)))) = true := by decide
      have hEq_or_inv : ∀ a ∈ L3c, ∀ b ∈ L3c, ∀ x : Fin 4,
          a x = x → b x = x → b = a ∨ b = a⁻¹ := by
        intro a ha b hb x hax hbx
        have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hEq_or_inv_b a ha) b hb) x (List.mem_finRange x)
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          decide_eq_true_eq] at h
        rcases h with (h1 | h2) | h3
        · exact absurd hax h1
        · exact absurd hbx h2
        · exact h3
      rcases hEq_or_inv c' ((h3_iff c' (hmem_S4 c')).mp hc'3.1) τ ((h3_iff τ (hmem_S4 τ)).mp hτ3)
          x1 hc'3.2 hx1 with rfl | rfl
      · exact hc'H
      · exact Subgroup.inv_mem _ hc'H
    have hA4_le : A4Subgroup ≤ H := by
      intro σ hσ
      have hgen_b : L_A4_all.all (fun a => L3c.any (fun x => L3c.any (fun y => decide (x * y = a)))) = true := by decide
      obtain ⟨x, hxL, hy_any⟩ := List.any_eq_true.mp (List.all_eq_true.mp hgen_b σ ((A4_mem_iff σ).mp hσ))
      obtain ⟨y, hyL, hxy⟩ := List.any_eq_true.mp hy_any
      rw [← of_decide_eq_true hxy]
      exact Subgroup.mul_mem _ (hall3 x ((h3_iff x (hmem_S4 x)).mpr hxL))
        (hall3 y ((h3_iff y (hmem_S4 y)).mpr hyL))
    by_cases hsub : H ≤ A4Subgroup
    · exact Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm hsub hA4_le))))
    · right; right; right; right
      rw [eq_top_iff]; intro τ _
      have hex_out : ∃ s ∈ H, s ∉ A4Subgroup := Set.not_subset.mp hsub
      obtain ⟨s, hsH, hsNot⟩ := hex_out
      by_cases hτA : τ ∈ A4Subgroup
      · exact hA4_le hτA
      · have hprodA : τ * s⁻¹ ∈ A4Subgroup := by
          have hsign_iff : ∀ a ∈ L_S4_all, a ∈ L_A4_all ↔ Equiv.Perm.sign a = 1 := by decide
          have hsτ : Equiv.Perm.sign τ ≠ 1 := fun h => hτA ((A4_mem_iff τ).mpr ((hsign_iff τ (hmem_S4 τ)).mpr h))
          have hss : Equiv.Perm.sign s ≠ 1 := fun h => hsNot ((A4_mem_iff s).mpr ((hsign_iff s (hmem_S4 s)).mpr h))
          have hτ_neg : Equiv.Perm.sign τ = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
            · exact absurd h hsτ
            · exact h
          have hs_neg : Equiv.Perm.sign s = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h
            · exact absurd h hss
            · exact h
          have hmul_s : Equiv.Perm.sign (τ * s⁻¹) = 1 := by
            rw [map_mul, map_inv, hτ_neg, hs_neg]; decide
          exact (A4_mem_iff _).mpr ((hsign_iff _ (hmem_S4 _)).mpr hmul_s)
        have : τ = (τ * s⁻¹) * s := by group
        rw [this]; exact Subgroup.mul_mem _ (hA4_le hprodA) hsH
  -- Case 3b: `H` has NO 3-cycle, and DOES contain a 4-cycle -> conjugate into `D_4` -> `C_4` or `D_4`!
  push Not at h3
  by_cases h4 : ∃ c ∈ H, ctype4 c = 4
  · obtain ⟨c, hcH, hc4⟩ := h4
    let L4c : List (Equiv.Perm (Fin 4)) :=
      [mkP4 1 2 3 0, mkP4 3 0 1 2, mkP4 1 3 0 2, mkP4 2 0 3 1, mkP4 2 3 1 0, mkP4 3 2 0 1]
    have h4_iff : ∀ a ∈ L_S4_all, ctype4 a = 4 ↔ a ∈ L4c := by decide
    have hconj4_b : L4c.all (fun a => L_S4_all.any (fun g => decide (g * a * g⁻¹ = mkP4 1 2 3 0))) = true := by decide
    obtain ⟨g, _, hg_b⟩ := List.any_eq_true.mp (List.all_eq_true.mp hconj4_b c ((h4_iff c (hmem_S4 c)).mp hc4))
    have hg : g * c * g⁻¹ = mkP4 1 2 3 0 := of_decide_eq_true hg_b
    refine ⟨g, ?_⟩
    let K := H.map (MulAut.conj g).toMonoidHom
    have hK_no3 : ∀ σ ∈ K, ctype4 σ ≠ 3 := by
      rintro _ ⟨τ, hτ, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hctype4_conj]; exact h3 τ hτ
    have hC4_le : C4Subgroup ≤ K := by
      rw [C4Subgroup, Subgroup.zpowers_le]
      exact ⟨c, hcH, hg⟩
    have hK_le_D4 : K ≤ D4Subgroup := by
      intro σ hσK
      by_contra hnotD4
      let r := mkP4 1 2 3 0
      have hrK : r ∈ K := hC4_le (Subgroup.mem_zpowers r)
      have hnotL8 : σ ∉ ([mkP4 0 1 2 3, mkP4 2 1 0 3, mkP4 0 3 2 1, mkP4 2 3 0 1,
          mkP4 1 0 3 2, mkP4 3 2 1 0, mkP4 1 2 3 0, mkP4 3 0 1 2] : List _) := by
        intro hmem; apply hnotD4
        have hrD : mkP4 1 2 3 0 ∈ D4Subgroup := Subgroup.subset_closure (Set.mem_insert _ _)
        have hsD : mkP4 2 1 0 3 ∈ D4Subgroup := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show mkP4 0 1 2 3 = 1 by decide]; exact Subgroup.one_mem _
        · exact hsD
        · have : mkP4 0 3 2 1 = mkP4 1 2 3 0 * mkP4 1 2 3 0 * mkP4 2 1 0 3 := by decide
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hrD hrD) hsD
        · have : mkP4 2 3 0 1 = mkP4 1 2 3 0 * mkP4 1 2 3 0 := by decide
          rw [this]; exact Subgroup.mul_mem _ hrD hrD
        · have : mkP4 1 0 3 2 = mkP4 2 1 0 3 * mkP4 1 2 3 0 := by decide
          rw [this]; exact Subgroup.mul_mem _ hsD hrD
        · have : mkP4 3 2 1 0 = mkP4 1 2 3 0 * mkP4 2 1 0 3 := by decide
          rw [this]; exact Subgroup.mul_mem _ hrD hsD
        · exact hrD
        · have : mkP4 3 0 1 2 = (mkP4 1 2 3 0)⁻¹ := by decide
          rw [this]; exact Subgroup.inv_mem _ hrD
      have hmake3 : ∀ a ∈ L_S4_all,
          a ∉ ([mkP4 0 1 2 3, mkP4 2 1 0 3, mkP4 0 3 2 1, mkP4 2 3 0 1,
                mkP4 1 0 3 2, mkP4 3 2 1 0, mkP4 1 2 3 0, mkP4 3 0 1 2] : List _) →
          ctype4 a = 3 ∨ ctype4 (a * r) = 3 ∨ ctype4 (a * r * r) = 3 ∨ ctype4 (a * r⁻¹) = 3 := by decide
      rcases hmake3 σ (hmem_S4 σ) hnotL8 with h | h | h | h
      · exact hK_no3 σ hσK h
      · exact hK_no3 (σ * r) (Subgroup.mul_mem _ hσK hrK) h
      · exact hK_no3 (σ * r * r) (Subgroup.mul_mem _ (Subgroup.mul_mem _ hσK hrK) hrK) h
      · exact hK_no3 (σ * r⁻¹) (Subgroup.mul_mem _ hσK (Subgroup.inv_mem _ hrK)) h
    by_cases hsubC4 : K ≤ C4Subgroup
    · exact Or.inr (Or.inl (le_antisymm hsubC4 hC4_le))
    · right; right; left
      apply le_antisymm hK_le_D4
      obtain ⟨s, hsK, hsNot⟩ := Set.not_subset.mp hsubC4
      -- `s ∈ D4Subgroup \ C4Subgroup` and `C4Subgroup ≤ K` -> `s` and `r = (0123)` generate `D4Subgroup`!
      have hsL8 : s ∈ ([mkP4 2 1 0 3, mkP4 0 3 2 1, mkP4 1 0 3 2, mkP4 3 2 1 0] : List _) := by
        let L8 : List (Equiv.Perm (Fin 4)) := [mkP4 0 1 2 3, mkP4 2 1 0 3, mkP4 0 3 2 1, mkP4 2 3 0 1,
            mkP4 1 0 3 2, mkP4 3 2 1 0, mkP4 1 2 3 0, mkP4 3 0 1 2]
        have hD4_in : ∀ x ∈ D4Subgroup, x ∈ L8 := by
          have hcl_b : L8.all (fun a => L8.all (fun b => L8.any (fun c => decide (a * b = c)))) = true := by decide
          have hinv_b : L8.all (fun a => L8.any (fun c => decide (a⁻¹ = c))) = true := by decide
          intro x hx
          refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
          · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> decide
          · decide
          · intro a b _ _ ha hb
            obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_b a ha) b hb)
            exact of_decide_eq_true hEq ▸ hc
          · intro a _ ha
            obtain ⟨c, hc, hEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hinv_b a ha)
            exact of_decide_eq_true hEq ▸ hc
        have h8 := hD4_in s (hK_le_D4 hsK)
        have hnot4 : s ∉ ([mkP4 0 1 2 3, mkP4 1 2 3 0, mkP4 2 3 0 1, mkP4 3 0 1 2] : List _) := by
          intro hm; apply hsNot
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · rw [show mkP4 0 1 2 3 = 1 by decide]; exact Subgroup.one_mem _
          · exact Subgroup.mem_zpowers _
          · have : mkP4 2 3 0 1 = mkP4 1 2 3 0 * mkP4 1 2 3 0 := by decide
            rw [this]; exact Subgroup.mul_mem _ (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
          · have : mkP4 3 0 1 2 = (mkP4 1 2 3 0)⁻¹ := by decide
            rw [this]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
        have hdiff : ∀ a ∈ L8, a ∉ ([mkP4 0 1 2 3, mkP4 1 2 3 0, mkP4 2 3 0 1, mkP4 3 0 1 2] : List _) →
            a ∈ ([mkP4 2 1 0 3, mkP4 0 3 2 1, mkP4 1 0 3 2, mkP4 3 2 1 0] : List _) := by decide
        exact hdiff s h8 hnot4
      have hrK : mkP4 1 2 3 0 ∈ K := hC4_le (Subgroup.mem_zpowers _)
      have h02K : mkP4 2 1 0 3 ∈ K := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsL8
        rcases hsL8 with rfl | rfl | rfl | rfl
        · exact hsK
        · have : mkP4 2 1 0 3 = mkP4 1 2 3 0 * mkP4 1 2 3 0 * mkP4 0 3 2 1 := by decide
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hrK hrK) hsK
        · have : mkP4 2 1 0 3 = mkP4 1 0 3 2 * (mkP4 1 2 3 0)⁻¹ := by decide
          rw [this]; exact Subgroup.mul_mem _ hsK (Subgroup.inv_mem _ hrK)
        · have : mkP4 2 1 0 3 = (mkP4 1 2 3 0)⁻¹ * mkP4 3 2 1 0 := by decide
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hrK) hsK
      rw [D4Subgroup, Subgroup.closure_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hrK
      · exact h02K
  -- Case 3c: `H` has NO 3-cycle and NO 4-cycle -> every element has `σ^2 = 1` -> `H = V4Subgroup`!
  push Not at h4
  refine ⟨1, Or.inl ?_⟩
  have hmap1 : H.map (MulAut.conj (1 : Equiv.Perm (Fin 4))).toMonoidHom = H := by
    ext x; simp [Subgroup.mem_map]
  rw [hmap1]
  have hsq1 : ∀ σ ∈ H, σ * σ = 1 := by
    have hsq_all : ∀ a ∈ L_S4_all, ctype4 a ≠ 3 → ctype4 a ≠ 4 → a * a = 1 := by decide
    intro σ hσ
    exact hsq_all σ (hmem_S4 σ) (h3 σ hσ) (h4 σ hσ)
  obtain ⟨h1, hh1, h1_0⟩ := htrans 0 1
  obtain ⟨h2, hh2, h2_0⟩ := htrans 0 2
  have h12 : h1 = mkP4 1 0 3 2 ∧ h2 = mkP4 2 3 0 1 := by
    have h1_opts : ∀ a ∈ L_S4_all, a * a = 1 → a 0 = 1 → a = mkP4 1 0 2 3 ∨ a = mkP4 1 0 3 2 := by decide
    have h2_opts : ∀ b ∈ L_S4_all, b * b = 1 → b 0 = 2 → b = mkP4 2 1 0 3 ∨ b = mkP4 2 3 0 1 := by decide
    have h1_c := h1_opts h1 (hmem_S4 h1) (hsq1 h1 hh1) h1_0
    have h2_c := h2_opts h2 (hmem_S4 h2) (hsq1 h2 hh2) h2_0
    have hsq12 := hsq1 (h1 * h2) (Subgroup.mul_mem _ hh1 hh2)
    rcases h1_c with rfl | rfl <;> rcases h2_c with rfl | rfl
    · exact absurd hsq12 (by decide)
    · exact absurd hsq12 (by decide)
    · exact absurd hsq12 (by decide)
    · exact ⟨rfl, rfl⟩
  have hV4_le : V4Subgroup ≤ H := by
    rw [V4Subgroup, Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h12.1 ▸ hh1
    · exact h12.2 ▸ hh2
  apply le_antisymm _ hV4_le
  intro σ hσ
  have hsq_s := hsq1 σ hσ
  have hsq_s1 := hsq1 (σ * mkP4 1 0 3 2) (Subgroup.mul_mem _ hσ (h12.1 ▸ hh1))
  have hsq_s2 := hsq1 (σ * mkP4 2 3 0 1) (Subgroup.mul_mem _ hσ (h12.2 ▸ hh2))
  have hin_all : ∀ a ∈ L_S4_all, a * a = 1 →
      (a * mkP4 1 0 3 2) * (a * mkP4 1 0 3 2) = 1 →
      (a * mkP4 2 3 0 1) * (a * mkP4 2 3 0 1) = 1 →
      a ∈ ([mkP4 0 1 2 3, mkP4 1 0 3 2, mkP4 2 3 0 1, mkP4 3 2 1 0] : List _) := by decide
  have hin := hin_all σ (hmem_S4 σ) hsq_s hsq_s1 hsq_s2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
  rcases hin with rfl | rfl | rfl | rfl
  · rw [show mkP4 0 1 2 3 = 1 by decide]; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  · have : mkP4 3 2 1 0 = mkP4 1 0 3 2 * mkP4 2 3 0 1 := by decide
    rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))

/-- Complete Order-4 Master Theorem: for EVERY subgroup `H ≤ S_4`, EVERY irreducible complex
matrix representation `ρ : H →* M_d(ℂ)`, and EVERY `4 × 4` complex Hermitian PSD matrix `A`,
`d_{χ_ρ}^H(A) ≤ d * per(A)`. -/
theorem lieb_general_subgroup_order_four
    (H : Subgroup (Equiv.Perm (Fin 4)))
    {d : ℕ} (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.PosSemidef) :
    (immanant H (repChar ρ) A).re ≤ (d : ℝ) * (permanent A).re := by
  have hd_pos : 0 < d := hρ.pos_deg
  suffices hcorr : ∀ B : Matrix (Fin 4) (Fin 4) ℂ, B.PosSemidef → (∀ i, B i i = 1) →
      (immanant H (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re by
    have hmain := reduce_to_correlation H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) hA (fun B hB hdiag => by
      have himm : immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) B = ((d : ℂ)⁻¹) * immanant H (repChar ρ) B := by
        unfold immanant; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
      rw [himm, show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have := mul_le_mul_of_nonneg_left (hcorr B hB hdiag) (inv_nonneg.mpr (le_of_lt hd_r))
      rwa [← mul_assoc, inv_mul_cancel₀ hd_r.ne', one_mul] at this)
    have himm : immanant H (fun σ => ((d : ℂ)⁻¹) * repChar ρ σ) A = ((d : ℂ)⁻¹) * immanant H (repChar ρ) A := by
      unfold immanant; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
    rw [himm, show ((d : ℂ)⁻¹) = (((d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hmain
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have := mul_le_mul_of_nonneg_left hmain (le_of_lt hd_r)
    rwa [← mul_assoc, mul_inv_cancel₀ hd_r.ne', one_mul] at this
  intro B hB hdiag
  rcases classify_subgroup_S4 H with ⟨k, hfix⟩ | ⟨g, h22⟩ | ⟨g, hcases⟩
  · -- Case 1: `H` fixes `k : Fin 4` -> restrict to `Fin 3` + `lieb_general_subgroup_order_three` + `lieb_split_one_any`!
    have hmove : ∀ (σ : H) (i : Fin 3), σ.1 (k.succAbove i) ≠ k := fun σ i h =>
      Fin.succAbove_ne k i (σ.1.injective (h.trans (hfix σ.1 σ.2).symm))
    have hmove_inv : ∀ (σ : H) (i : Fin 3), σ.1.symm (k.succAbove i) ≠ k := fun σ i h => by
      have : k.succAbove i = σ.1 k :=
        (Equiv.apply_symm_apply σ.1 (k.succAbove i)).symm.trans (congrArg σ.1 h)
      exact Fin.succAbove_ne k i (this.trans (hfix σ.1 σ.2))
    let fwd (σ : H) (i : Fin 3) : Fin 3 := Classical.choose (Fin.exists_succAbove_eq (hmove σ i))
    let bwd (σ : H) (i : Fin 3) : Fin 3 := Classical.choose (Fin.exists_succAbove_eq (hmove_inv σ i))
    have hfwd : ∀ (σ : H) (i : Fin 3), k.succAbove (fwd σ i) = σ.1 (k.succAbove i) :=
      fun σ i => Classical.choose_spec (Fin.exists_succAbove_eq (hmove σ i))
    have hbwd : ∀ (σ : H) (i : Fin 3), k.succAbove (bwd σ i) = σ.1.symm (k.succAbove i) :=
      fun σ i => Classical.choose_spec (Fin.exists_succAbove_eq (hmove_inv σ i))
    let restrict : H →* Equiv.Perm (Fin 3) :=
      { toFun := fun σ =>
          { toFun := fwd σ
            invFun := bwd σ
            left_inv := fun i => Fin.succAbove_right_injective (p := k) (by rw [hbwd, hfwd, Equiv.symm_apply_apply])
            right_inv := fun i => Fin.succAbove_right_injective (p := k) (by rw [hfwd, hbwd, Equiv.apply_symm_apply]) }
        map_one' := by ext i; exact congrArg Fin.val (Fin.succAbove_right_injective (p := k) (by simpa using hfwd 1 i))
        map_mul' := fun σ τ => by
          ext i; exact congrArg Fin.val (Fin.succAbove_right_injective (p := k) (by
            change k.succAbove (fwd (σ * τ) i) = k.succAbove (fwd σ (fwd τ i)); rw [hfwd, hfwd, hfwd]; rfl)) }
    have hrest_inj : Function.Injective restrict := by
      intro σ τ h; ext x
      by_cases hxk : x = k
      · rw [hxk, hfix σ.1 σ.2, hfix τ.1 τ.2]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
        have hi : fwd σ i = fwd τ i := Equiv.congr_fun h i
        exact congrArg Fin.val ((hfwd σ i).symm.trans ((congrArg k.succAbove hi).trans (hfwd τ i)))
    let H3 : Subgroup (Equiv.Perm (Fin 3)) := restrict.range
    let eH : H3 ≃* H := (MulEquiv.ofBijective restrict.rangeRestrict
      ⟨fun a b hab => hrest_inj (congrArg Subtype.val hab), restrict.rangeRestrict_surjective⟩).symm
    let ρ3 : H3 →* Matrix (Fin d) (Fin d) ℂ := ρ.comp eH.toMonoidHom
    have hρ3 : @IsIrredMatrixRep H3 _ (Subtype.fintype (· ∈ H3)) d ρ3 := by
      have h' := isIrredMatrixRep_comp_equiv eH hρ; convert h'
    let B3 : Matrix (Fin 3) (Fin 3) ℂ := B.submatrix k.succAbove k.succAbove
    have h3 := lieb_general_subgroup_order_three H3 ρ3 (by convert hρ3) (hB.submatrix k.succAbove)
    have himm_eq : immanant H (repChar ρ) B = immanant H3 (repChar ρ3) B3 := by
      unfold immanant
      have hsum_eq : ∑ τ : H3, repChar ρ3 τ * ∏ i : Fin 3, B3 i (τ.1 i) =
          ∑ σ : H, repChar ρ σ * ∏ j : Fin 4, B j (σ.1 j) := by
        refine Fintype.sum_equiv eH.toEquiv _ _ (fun τ => ?_)
        congr 1
        change ∏ i : Fin 3, B3 i (τ.1 i) = ∏ j : Fin 4, B j ((eH τ).1 j)
        rw [Fin.prod_univ_succAbove (fun j => B j ((eH τ).1 j)) k, hfix (eH τ).1 (eH τ).2, hdiag k, one_mul]
        apply Finset.prod_congr rfl; intro i _
        have hτ_eq : restrict (eH τ) = τ.1 := congrArg Subtype.val (eH.symm_apply_apply τ)
        have hk_eq : k.succAbove (τ.1 i) = (eH τ).1 (k.succAbove i) := by rw [← hτ_eq]; exact hfwd (eH τ) i
        simp only [B3, Matrix.submatrix_apply, hk_eq]
      convert hsum_eq.symm
    have hlieb := lieb_split_one_any hB k
    rw [hdiag k, one_mul] at hlieb
    rw [himm_eq]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  · -- Case 2: `H` is conjugate into `S_2 × S_2` (every element of `K = g H g⁻¹` lies in `{1, (01), (23), (01)(23)}`)!
    let K := H.map (MulAut.conj g).toMonoidHom
    let eK : K ≃* H :=
      { toFun := fun τ => ⟨g⁻¹ * τ.1 * g, by
          rcases τ.2 with ⟨s, hs, hEq⟩; rw [← hEq]; simpa [MulAut.conj_apply, mul_assoc] using hs⟩
        invFun := fun σ => ⟨g * σ.1 * g⁻¹, ⟨σ.1, σ.2, rfl⟩⟩
        left_inv := fun τ => by ext; simp [mul_assoc]
        right_inv := fun σ => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    let ρK : K →* Matrix (Fin d) (Fin d) ℂ := ρ.comp eK.toMonoidHom
    let Bg : Matrix (Fin 4) (Fin 4) ℂ := B.submatrix (⇑(g⁻¹)) (⇑(g⁻¹))
    have hBg : Bg.PosSemidef := hB.submatrix (⇑(g⁻¹))
    have hBg_diag : ∀ i, Bg i i = 1 := fun i => hdiag (g⁻¹ i)
    have himm_K : immanant H (repChar ρ) B = immanant K (repChar ρK) Bg := by
      have hc := immanant_conj_subgroup H g (repChar ρK) Bg
      have hsub : Bg.submatrix g g = B := by ext i j; simp [Bg]
      rw [hsub] at hc
      rw [hc]; unfold immanant
      apply Finset.sum_congr rfl; intro σ _
      congr 1
      change repChar ρ σ = repChar ρ (eK ⟨g * σ.1 * g⁻¹, ⟨σ.1, σ.2, rfl⟩⟩)
      congr 1; ext; simp [eK, mul_assoc]
    rw [himm_K, ← permanent_submatrix_perm g⁻¹ B]
    have htri := immanant_re_le_deg_mul_modsum K ρK Bg
    have hK_sub : ∀ τ : K, τ.1 ∈ ([mkP4 0 1 2 3, mkP4 1 0 2 3, mkP4 0 1 3 2, mkP4 1 0 3 2] : List _) := by
      have hK_sub_all : ∀ x : Equiv.Perm (Fin 4), x 0 < 2 → x 1 < 2 →
          x ∈ ([mkP4 0 1 2 3, mkP4 1 0 2 3, mkP4 0 1 3 2, mkP4 1 0 3 2] : List _) := by decide
      intro τ
      rcases τ.2 with ⟨σ, hσ, hEq⟩
      have hlt := h22 σ hσ
      have hτ : τ.1 0 < 2 ∧ τ.1 1 < 2 := by rw [← hEq]; exact hlt
      exact hK_sub_all τ.1 hτ.1 hτ.2
    let L4 : List (Equiv.Perm (Fin 4)) := [mkP4 0 1 2 3, mkP4 1 0 2 3, mkP4 0 1 3 2, mkP4 1 0 3 2]
    have hsum_le : ∑ τ : K, ‖∏ i : Fin 4, Bg i (τ.1 i)‖ ≤ ∑ τ ∈ L4.toFinset, ‖∏ i : Fin 4, Bg i (τ i)‖ := by
      have h1 : ∑ τ : K, ‖∏ i : Fin 4, Bg i (τ.1 i)‖ =
          ∑ τ ∈ L4.toFinset.filter (fun σ => σ ∈ K), ‖∏ i : Fin 4, Bg i (τ i)‖ :=
        Finset.sum_nbij Subtype.val
          (fun τ _ => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hK_sub τ), τ.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
    have hL4_eq : ∑ τ ∈ L4.toFinset, ‖∏ i : Fin 4, Bg i (τ i)‖ =
        (1 + yEntry Bg 0 1) * (1 + yEntry Bg 2 3) := by
      rw [List.sum_toFinset _ (by decide : L4.Nodup)]
      have hHerm : ∀ a b, Bg b a = starRingEnd ℂ (Bg a b) := fun a b => by
        have := congrFun (congrFun hBg.isHermitian.eq b) a; simpa [Matrix.conjTranspose_apply] using this.symm
      have hn : ∀ a b, ‖Bg a b * Bg b a‖ = yEntry Bg a b := fun a b => by
        rw [hHerm a b, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]; rfl
      simp only [L4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.prod_univ_four]
      have e0 : mkP4 0 1 2 3 0 = 0 ∧ mkP4 0 1 2 3 1 = 1 ∧ mkP4 0 1 2 3 2 = 2 ∧ mkP4 0 1 2 3 3 = 3 := by decide
      have e1 : mkP4 1 0 2 3 0 = 1 ∧ mkP4 1 0 2 3 1 = 0 ∧ mkP4 1 0 2 3 2 = 2 ∧ mkP4 1 0 2 3 3 = 3 := by decide
      have e2 : mkP4 0 1 3 2 0 = 0 ∧ mkP4 0 1 3 2 1 = 1 ∧ mkP4 0 1 3 2 2 = 3 ∧ mkP4 0 1 3 2 3 = 2 := by decide
      have e3 : mkP4 1 0 3 2 0 = 1 ∧ mkP4 1 0 3 2 1 = 0 ∧ mkP4 1 0 3 2 2 = 3 ∧ mkP4 1 0 3 2 3 = 2 := by decide
      rw [e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
        e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2]
      simp only [hBg_diag, one_mul, mul_one, norm_one, add_zero]
      have hn2 : ∀ a b, ‖Bg a b‖ * ‖Bg b a‖ = yEntry Bg a b := fun a b => by rw [← norm_mul, hn a b]
      simp only [norm_mul]
      rw [show ‖Bg 0 1‖ * ‖Bg 1 0‖ * ‖Bg 2 3‖ * ‖Bg 3 2‖ = (‖Bg 0 1‖ * ‖Bg 1 0‖) * (‖Bg 2 3‖ * ‖Bg 3 2‖) by ring,
        hn2, hn2]; ring
    have hlb := lieb_block_2_2 hBg
    have hp1 := permanent_fin2_herm (hBg.submatrix ![0, 1]).isHermitian
    have hp2 := permanent_fin2_herm (hBg.submatrix ![2, 3]).isHermitian
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hBg_diag, one_mul] at hp1 hp2
    rw [hp1, hp2] at hlb
    have heq1 : yEntry (Bg.submatrix ![0, 1] ![0, 1]) 0 1 = yEntry Bg 0 1 := rfl
    have heq2 : yEntry (Bg.submatrix ![2, 3] ![2, 3]) 0 1 = yEntry Bg 2 3 := rfl
    have hre_lb : ((1 + (yEntry Bg 0 1 : ℂ)) * (1 + (yEntry Bg 2 3 : ℂ))).re =
        (1 + yEntry Bg 0 1) * (1 + yEntry Bg 2 3) := by simp [Complex.mul_re]
    rw [heq1, heq2, hre_lb] at hlb
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  · -- Case 3: `H` is conjugate to one of `V_4, C_4, D_4, A_4, S_4`!
    let K := H.map (MulAut.conj g).toMonoidHom
    let eK : K ≃* H :=
      { toFun := fun τ => ⟨g⁻¹ * τ.1 * g, by
          rcases τ.2 with ⟨s, hs, hEq⟩; rw [← hEq]; simpa [MulAut.conj_apply, mul_assoc] using hs⟩
        invFun := fun σ => ⟨g * σ.1 * g⁻¹, ⟨σ.1, σ.2, rfl⟩⟩
        left_inv := fun τ => by ext; simp [mul_assoc]
        right_inv := fun σ => by ext; simp [mul_assoc]
        map_mul' := fun a b => by ext; simp [mul_assoc] }
    let ρK : K →* Matrix (Fin d) (Fin d) ℂ := ρ.comp eK.toMonoidHom
    have hρK : IsIrredMatrixRep ρK := isIrredMatrixRep_comp_equiv eK hρ
    let Bg : Matrix (Fin 4) (Fin 4) ℂ := B.submatrix (⇑(g⁻¹)) (⇑(g⁻¹))
    have hBg : Bg.PosSemidef := hB.submatrix (⇑(g⁻¹))
    have hBg_diag : ∀ i, Bg i i = 1 := fun i => hdiag (g⁻¹ i)
    have himm_K : immanant H (repChar ρ) B = immanant K (repChar ρK) Bg := by
      have hc := immanant_conj_subgroup H g (repChar ρK) Bg
      have hsub : Bg.submatrix g g = B := by ext i j; simp [Bg]
      rw [hsub] at hc; rw [hc]; unfold immanant
      apply Finset.sum_congr rfl; intro σ _; congr 1
      change repChar ρ σ = repChar ρ (eK ⟨g * σ.1 * g⁻¹, ⟨σ.1, σ.2, rfl⟩⟩)
      congr 1; ext; simp [eK, mul_assoc]
    rw [himm_K, ← permanent_submatrix_perm g⁻¹ B]
    have hdispatch : ∀ (K' : Subgroup (Equiv.Perm (Fin 4))) (hEq : K = K'),
        (∀ (ρ' : K' →* Matrix (Fin d) (Fin d) ℂ), IsIrredMatrixRep ρ' →
          (immanant K' (repChar ρ') Bg).re ≤ (d : ℝ) * (permanent Bg).re) →
        (immanant K (repChar ρK) Bg).re ≤ (d : ℝ) * (permanent Bg).re := by
      intro K' hEq hprove
      subst hEq
      exact hprove ρK hρK
    rcases hcases with hV4 | hC4 | hD4 | hA4 | hS4
    · exact hdispatch V4Subgroup hV4 (fun ρ' _ => V4_corr ρ' hBg hBg_diag)
    · exact hdispatch C4Subgroup hC4 (fun ρ' _ => C4_corr ρ' hBg hBg_diag)
    · exact hdispatch D4Subgroup hD4 (fun ρ' hρ' => D4_irred_corr ρ' hρ' hBg hBg_diag)
    · exact hdispatch A4Subgroup hA4 (fun ρ' hρ' => A4_irred_corr ρ' hρ' hBg hBg_diag)
    · exact hdispatch ⊤ hS4 (fun ρ' hρ' => S4_irred_corr ρ' hρ' hBg hBg_diag)

end LiebSubgroup
