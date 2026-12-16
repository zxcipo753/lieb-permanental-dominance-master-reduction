module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb
public import LiebMasterReductionLean.FiveCaseBlockBounds
public import LiebMasterReductionLean.FiveCaseOrder3
public import LiebMasterReductionLean.FiveCaseOrder4
public import LiebMasterReductionLean.FiveCaseOrder5Crossing
public import LiebMasterReductionLean.FiveCaseCertF20

@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h : (Finset.univ : Finset (Fin 10)) = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)).toFinset := by decide
  rw [h, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

/-! ### Complete Theory of `S_5` and `A_5` Immanants (Order `n = 5`)

This file establishes:
1. All 8 `A_5`-conjugacy class sums (`1, T2_5, T22_5, T3_5, T23_5, T4_5, T5_a, T5_b`) and the
   universal class-function expansion `sum_S5_A5_class_corr`.
2. Explicit functorial pure-`ℤ` matrix representations for ALL 7 irreducible representations of `S_5`
   (`[5], [1^5], [4,1], [2,1^3], [3,1,1], [3,2], [2,2,1]`).
3. Elementary proofs of ALL 7 `S_5` permanental-dominance inequalities (`S5_seven_immanants_le_per5`),
   including our exact `(2,3)` crossing identity for `[3,2]`, spectral hook bound for `[2,1^3]`,
   and `|T5| ≤ (8/5) T22` for `[3,1,1]`.
4. Character completeness for `S_5` (`S5_irred_corr`) and `A_5` (`A5_irred_corr`, constructing
   `χ_{3a}, χ_{3b}` via a 2-generator `6 × 3` intertwiner inside `Λ²(std_5)` over `ℤ[√5]`).
-/

/-! #### 1. Edge Coordinates, Cycle-Type Sums, and Universal Class Expansion on `Fin 5` -/

/-- The 10 squared off-diagonal moduli `|B_{uv}|²`, ordered identically to `CertF20.edgeIdx`:
`0:(0,1), 1:(1,2), 2:(2,3), 3:(3,4), 4:(0,4), 5:(2,4), 6:(0,3), 7:(1,4), 8:(0,2), 9:(1,3)`. -/
def yOfB (B : Matrix (Fin 5) (Fin 5) ℂ) : Fin 10 → ℝ
  | 0 => yEntry B 0 1
  | 1 => yEntry B 1 2
  | 2 => yEntry B 2 3
  | 3 => yEntry B 3 4
  | 4 => yEntry B 0 4
  | 5 => yEntry B 2 4
  | 6 => yEntry B 0 3
  | 7 => yEntry B 1 4
  | 8 => yEntry B 0 2
  | 9 => yEntry B 1 3

def T2_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  ∑ i : Fin 10, yOfB B i

def Mdiag_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  yOfB B 0 * yOfB B 5 + yOfB B 1 * yOfB B 6 + yOfB B 2 * yOfB B 7 +
  yOfB B 3 * yOfB B 8 + yOfB B 4 * yOfB B 9

def Mout_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  yOfB B 0 * yOfB B 2 + yOfB B 1 * yOfB B 3 + yOfB B 2 * yOfB B 4 +
  yOfB B 3 * yOfB B 0 + yOfB B 4 * yOfB B 1

def Min_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  yOfB B 5 * yOfB B 6 + yOfB B 6 * yOfB B 7 + yOfB B 7 * yOfB B 8 +
  yOfB B 8 * yOfB B 9 + yOfB B 9 * yOfB B 5

def T22_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  Mdiag_5 B + Mout_5 B + Min_5 B

def T3_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  T3 (B.submatrix ![0, 1, 2] ![0, 1, 2]) + T3 (B.submatrix ![0, 1, 3] ![0, 1, 3]) +
  T3 (B.submatrix ![0, 1, 4] ![0, 1, 4]) + T3 (B.submatrix ![0, 2, 3] ![0, 2, 3]) +
  T3 (B.submatrix ![0, 2, 4] ![0, 2, 4]) + T3 (B.submatrix ![0, 3, 4] ![0, 3, 4]) +
  T3 (B.submatrix ![1, 2, 3] ![1, 2, 3]) + T3 (B.submatrix ![1, 2, 4] ![1, 2, 4]) +
  T3 (B.submatrix ![1, 3, 4] ![1, 3, 4]) + T3 (B.submatrix ![2, 3, 4] ![2, 3, 4])

def T23_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  yEntry B 3 4 * T3 (B.submatrix ![0, 1, 2] ![0, 1, 2]) +
  yEntry B 2 4 * T3 (B.submatrix ![0, 1, 3] ![0, 1, 3]) +
  yEntry B 2 3 * T3 (B.submatrix ![0, 1, 4] ![0, 1, 4]) +
  yEntry B 1 4 * T3 (B.submatrix ![0, 2, 3] ![0, 2, 3]) +
  yEntry B 1 3 * T3 (B.submatrix ![0, 2, 4] ![0, 2, 4]) +
  yEntry B 1 2 * T3 (B.submatrix ![0, 3, 4] ![0, 3, 4]) +
  yEntry B 0 4 * T3 (B.submatrix ![1, 2, 3] ![1, 2, 3]) +
  yEntry B 0 3 * T3 (B.submatrix ![1, 2, 4] ![1, 2, 4]) +
  yEntry B 0 2 * T3 (B.submatrix ![1, 3, 4] ![1, 3, 4]) +
  yEntry B 0 1 * T3 (B.submatrix ![2, 3, 4] ![2, 3, 4])

def T4_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  ∑ k : Fin 5, T4_4 (B.submatrix k.succAbove k.succAbove)

def T5_a (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  2 * ((B 0 1 * B 1 2 * B 2 3 * B 3 4 * B 4 0).re +
       (B 0 1 * B 1 3 * B 3 4 * B 4 2 * B 2 0).re +
       (B 0 1 * B 1 4 * B 4 2 * B 2 3 * B 3 0).re +
       (B 0 2 * B 2 1 * B 1 4 * B 4 3 * B 3 0).re +
       (B 0 2 * B 2 3 * B 3 1 * B 1 4 * B 4 0).re +
       (B 0 3 * B 3 1 * B 1 2 * B 2 4 * B 4 0).re)

def T5_b (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ :=
  2 * ((B 0 1 * B 1 2 * B 2 4 * B 4 3 * B 3 0).re +
       (B 0 1 * B 1 3 * B 3 2 * B 2 4 * B 4 0).re +
       (B 0 1 * B 1 4 * B 4 3 * B 3 2 * B 2 0).re +
       (B 0 2 * B 2 1 * B 1 3 * B 3 4 * B 4 0).re +
       (B 0 2 * B 2 4 * B 4 1 * B 1 3 * B 3 0).re +
       (B 0 3 * B 3 2 * B 2 1 * B 1 4 * B 4 0).re)

def T5_5 (B : Matrix (Fin 5) (Fin 5) ℂ) : ℝ := T5_a B + T5_b B

def mkP5 (a b c d e : Fin 5) : Equiv.Perm (Fin 5) :=
  let v : Fin 5 → Fin 5 := ![a, b, c, d, e]
  let inv : Fin 5 → Fin 5 := fun y => ((List.finRange 5).find? (fun x => decide (v x = y))).getD 0
  if h : (∀ x : Fin 5, inv (v x) = x) ∧ (∀ y : Fin 5, v (inv y) = y) then
    ⟨v, inv, h.1, h.2⟩
  else 1

private def L_S5_0 : List (Equiv.Perm (Fin 5)) := [mkP5 0 1 2 3 4]

private def L_S5_1 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 1 0 2 3 4, mkP5 0 2 1 3 4, mkP5 0 1 3 2 4, mkP5 0 1 2 4 3, mkP5 4 1 2 3 0,
   mkP5 0 1 4 3 2, mkP5 3 1 2 0 4, mkP5 0 4 2 3 1, mkP5 2 1 0 3 4, mkP5 0 3 2 1 4]

private def L_S5_2 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 1 0 4 3 2, mkP5 3 2 1 0 4, mkP5 0 4 3 2 1, mkP5 2 1 0 4 3, mkP5 4 3 2 1 0,
   mkP5 1 0 3 2 4, mkP5 0 2 1 4 3, mkP5 4 1 3 2 0, mkP5 1 0 2 4 3, mkP5 4 2 1 3 0,
   mkP5 3 1 4 0 2, mkP5 3 4 2 0 1, mkP5 2 4 0 3 1, mkP5 2 3 0 1 4, mkP5 0 3 4 1 2]

private def L_S5_3 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 1 2 0 3 4, mkP5 2 0 1 3 4, mkP5 1 3 2 0 4, mkP5 3 0 2 1 4,
   mkP5 1 4 2 3 0, mkP5 4 0 2 3 1, mkP5 2 1 3 0 4, mkP5 3 1 0 2 4,
   mkP5 2 1 4 3 0, mkP5 4 1 0 3 2, mkP5 3 1 2 4 0, mkP5 4 1 2 0 3,
   mkP5 0 2 3 1 4, mkP5 0 3 1 2 4, mkP5 0 2 4 3 1, mkP5 0 4 1 3 2,
   mkP5 0 3 2 4 1, mkP5 0 4 2 1 3, mkP5 0 1 3 4 2, mkP5 0 1 4 2 3]

private def L_S5_4 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 1 2 0 4 3, mkP5 2 0 1 4 3, mkP5 1 3 4 0 2, mkP5 3 0 4 1 2,
   mkP5 1 4 3 2 0, mkP5 4 0 3 2 1, mkP5 2 4 3 0 1, mkP5 3 4 0 2 1,
   mkP5 2 3 4 1 0, mkP5 4 3 0 1 2, mkP5 3 2 1 4 0, mkP5 4 2 1 0 3,
   mkP5 4 2 3 1 0, mkP5 4 3 1 2 0, mkP5 3 2 4 0 1, mkP5 3 4 1 0 2,
   mkP5 2 3 0 4 1, mkP5 2 4 0 1 3, mkP5 1 0 3 4 2, mkP5 1 0 4 2 3]

private def L_S5_5 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 0 2 3 4 1, mkP5 0 4 1 2 3, mkP5 0 2 4 1 3, mkP5 0 3 1 4 2, mkP5 0 3 4 2 1, mkP5 0 4 3 1 2,
   mkP5 2 1 3 4 0, mkP5 4 1 0 2 3, mkP5 2 1 4 0 3, mkP5 3 1 0 4 2, mkP5 3 1 4 2 0, mkP5 4 1 3 0 2,
   mkP5 1 3 2 4 0, mkP5 4 0 2 1 3, mkP5 1 4 2 0 3, mkP5 3 0 2 4 1, mkP5 3 4 2 1 0, mkP5 4 3 2 0 1,
   mkP5 1 2 4 3 0, mkP5 4 0 1 3 2, mkP5 1 4 0 3 2, mkP5 2 0 4 3 1, mkP5 2 4 1 3 0, mkP5 4 2 0 3 1,
   mkP5 1 2 3 0 4, mkP5 3 0 1 2 4, mkP5 1 3 0 2 4, mkP5 2 0 3 1 4, mkP5 2 3 1 0 4, mkP5 3 2 0 1 4]

private def L_S5_6 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 1 2 3 4 0, mkP5 4 0 1 2 3, mkP5 1 3 0 4 2, mkP5 2 0 4 1 3,
   mkP5 1 4 3 0 2, mkP5 3 0 4 2 1, mkP5 2 4 1 0 3, mkP5 3 2 0 4 1,
   mkP5 2 4 3 1 0, mkP5 4 3 0 2 1, mkP5 3 2 4 1 0, mkP5 4 3 1 0 2]

private def L_S5_7 : List (Equiv.Perm (Fin 5)) :=
  [mkP5 1 2 4 0 3, mkP5 3 0 1 4 2, mkP5 1 3 4 2 0, mkP5 4 0 3 1 2,
   mkP5 1 4 0 2 3, mkP5 2 0 3 4 1, mkP5 2 3 1 4 0, mkP5 4 2 0 1 3,
   mkP5 2 3 4 0 1, mkP5 3 4 0 1 2, mkP5 3 4 1 2 0, mkP5 4 2 3 0 1]

/-- 8-class classifier refining `S_5` cycle types by splitting 5-cycles into `A_5`-conjugacy classes
`6 = 5a` (class of `(01234)`) and `7 = 5b` (class of `(02413)`). Pure `O(1)` evaluation! -/
def ctype5A5 (σ : Equiv.Perm (Fin 5)) : Fin 8 :=
  let fix : ℕ :=
    (if σ 0 = 0 then 1 else 0) + (if σ 1 = 1 then 1 else 0) +
    (if σ 2 = 2 then 1 else 0) + (if σ 3 = 3 then 1 else 0) + (if σ 4 = 4 then 1 else 0)
  if fix = 5 then 0
  else if fix = 3 then 1
  else if fix = 2 then 3
  else if fix = 1 then (if σ (σ 0) = 0 ∧ σ (σ 1) = 1 ∧ σ (σ 2) = 2 then 2 else 5)
  else if σ (σ (σ 0)) = 0 ∨ σ (σ 0) = 0 then 4
  else
    let a := (σ 0).val; let b := (σ (σ 0)).val
    let c := (σ (σ (σ 0))).val; let d := (σ (σ (σ (σ 0)))).val
    let invs : ℕ :=
      (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if d < a then 1 else 0) +
      (if c < b then 1 else 0) + (if d < b then 1 else 0) + (if d < c then 1 else 0)
    if invs % 2 = 0 then 6 else 7

/-- 7-class `S_5` cycle-type classifier (`0:(1^5), 1:(2), 2:(2,2), 3:(3), 4:(3,2), 5:(4), 6:(5)`). -/
def ctype5 (σ : Equiv.Perm (Fin 5)) : Fin 7 :=
  match ctype5A5 σ with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6

private lemma S5_class_filter_eq :
    (Finset.univ.filter (fun σ => ctype5A5 σ = 0)) = L_S5_0.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 1)) = L_S5_1.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 2)) = L_S5_2.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 3)) = L_S5_3.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 4)) = L_S5_4.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 5)) = L_S5_5.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 6)) = L_S5_6.toFinset ∧
    (Finset.univ.filter (fun σ => ctype5A5 σ = 7)) = L_S5_7.toFinset ∧
    L_S5_0.Nodup ∧ L_S5_1.Nodup ∧ L_S5_2.Nodup ∧ L_S5_3.Nodup ∧
    L_S5_4.Nodup ∧ L_S5_5.Nodup ∧ L_S5_6.Nodup ∧ L_S5_7.Nodup := by
  have hnd0 : L_S5_0.Nodup := by decide
  have hnd1 : L_S5_1.Nodup := by decide
  have hnd2 : L_S5_2.Nodup := by decide
  have hnd3 : L_S5_3.Nodup := by decide
  have hnd4 : L_S5_4.Nodup := by decide
  have hnd5 : L_S5_5.Nodup := by decide
  have hnd6 : L_S5_6.Nodup := by decide
  have hnd7 : L_S5_7.Nodup := by decide
  have hall0 : L_S5_0.all (fun σ => decide (ctype5A5 σ = 0)) = true := by decide
  have hall1 : L_S5_1.all (fun σ => decide (ctype5A5 σ = 1)) = true := by decide
  have hall2 : L_S5_2.all (fun σ => decide (ctype5A5 σ = 2)) = true := by decide
  have hall3 : L_S5_3.all (fun σ => decide (ctype5A5 σ = 3)) = true := by decide
  have hall4 : L_S5_4.all (fun σ => decide (ctype5A5 σ = 4)) = true := by decide
  have hall5 : L_S5_5.all (fun σ => decide (ctype5A5 σ = 5)) = true := by decide
  have hall6 : L_S5_6.all (fun σ => decide (ctype5A5 σ = 6)) = true := by decide
  have hall7 : L_S5_7.all (fun σ => decide (ctype5A5 σ = 7)) = true := by decide
  have hsub : ∀ (L : List (Equiv.Perm (Fin 5))) (k : Fin 8),
      L.all (fun σ => decide (ctype5A5 σ = k)) = true →
      L.toFinset ⊆ Finset.univ.filter (fun σ => ctype5A5 σ = k) := by
    intro L k hall σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (List.all_eq_true.mp hall σ (List.mem_toFinset.mp hσ))⟩
  have hs0 := hsub L_S5_0 0 hall0; have hs1 := hsub L_S5_1 1 hall1
  have hs2 := hsub L_S5_2 2 hall2; have hs3 := hsub L_S5_3 3 hall3
  have hs4 := hsub L_S5_4 4 hall4; have hs5 := hsub L_S5_5 5 hall5
  have hs6 := hsub L_S5_6 6 hall6; have hs7 := hsub L_S5_7 7 hall7
  have hc0 : 1 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 0)).card := by
    have h := Finset.card_le_card hs0; rwa [List.toFinset_card_of_nodup hnd0] at h
  have hc1 : 10 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 1)).card := by
    have h := Finset.card_le_card hs1; rwa [List.toFinset_card_of_nodup hnd1] at h
  have hc2 : 15 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 2)).card := by
    have h := Finset.card_le_card hs2; rwa [List.toFinset_card_of_nodup hnd2] at h
  have hc3 : 20 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 3)).card := by
    have h := Finset.card_le_card hs3; rwa [List.toFinset_card_of_nodup hnd3] at h
  have hc4 : 20 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 4)).card := by
    have h := Finset.card_le_card hs4; rwa [List.toFinset_card_of_nodup hnd4] at h
  have hc5 : 30 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 5)).card := by
    have h := Finset.card_le_card hs5; rwa [List.toFinset_card_of_nodup hnd5] at h
  have hc6 : 12 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 6)).card := by
    have h := Finset.card_le_card hs6; rwa [List.toFinset_card_of_nodup hnd6] at h
  have hc7 : 12 ≤ (Finset.univ.filter (fun σ => ctype5A5 σ = 7)).card := by
    have h := Finset.card_le_card hs7; rwa [List.toFinset_card_of_nodup hnd7] at h
  have htot : ∑ k : Fin 8, (Finset.univ.filter (fun σ => ctype5A5 σ = k)).card = 120 := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin 5))))
      (t := (Finset.univ : Finset (Fin 8))) (g := ctype5A5) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [h1]; decide
  rw [Fin.sum_univ_eight] at htot
  have heq : ∀ (L : List (Equiv.Perm (Fin 5))) (k : Fin 8) (hnd : L.Nodup),
      L.toFinset ⊆ Finset.univ.filter (fun σ => ctype5A5 σ = k) →
      (Finset.univ.filter (fun σ => ctype5A5 σ = k)).card ≤ L.length →
      Finset.univ.filter (fun σ => ctype5A5 σ = k) = L.toFinset := fun L k hnd hs hle =>
    (Finset.eq_of_subset_of_card_le hs (by rwa [List.toFinset_card_of_nodup hnd])).symm
  exact ⟨heq _ 0 hnd0 hs0 (by show _ ≤ 1; omega), heq _ 1 hnd1 hs1 (by show _ ≤ 10; omega),
         heq _ 2 hnd2 hs2 (by show _ ≤ 15; omega), heq _ 3 hnd3 hs3 (by show _ ≤ 20; omega),
         heq _ 4 hnd4 hs4 (by show _ ≤ 20; omega), heq _ 5 hnd5 hs5 (by show _ ≤ 30; omega),
         heq _ 6 hnd6 hs6 (by show _ ≤ 12; omega), heq _ 7 hnd7 hs7 (by show _ ≤ 12; omega),
         hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6, hnd7⟩

/-- Explicit `O(1)` conjugator sending `repS5 (ctype5 σ)` to `σ`. -/
private def conjS5 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  let all5 : List (Fin 5) := [0, 1, 2, 3, 4]
  match ctype5 σ with
  | 0 => 1
  | 1 =>
    let a := (all5.find? (fun i => decide (σ i ≠ i))).getD 0
    let b := σ a
    let r := all5.filter (fun i => decide (i ≠ a ∧ i ≠ b))
    mkP5 a b (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)
  | 2 =>
    let w := (all5.find? (fun i => decide (σ i = i))).getD 0
    let a := (all5.find? (fun i => decide (i ≠ w))).getD 0
    let b := σ a
    let c := (all5.find? (fun i => decide (i ≠ w ∧ i ≠ a ∧ i ≠ b))).getD 0
    mkP5 a b c (σ c) w
  | 3 =>
    let a := (all5.find? (fun i => decide (σ i ≠ i))).getD 0
    let b := σ a
    let c := σ b
    let r := all5.filter (fun i => decide (i ≠ a ∧ i ≠ b ∧ i ≠ c))
    mkP5 a b c (r.getD 0 0) (r.getD 1 0)
  | 4 =>
    let a := (all5.find? (fun i => decide (σ (σ i) ≠ i))).getD 0
    let b := σ a
    let c := σ b
    let r := all5.filter (fun i => decide (i ≠ a ∧ i ≠ b ∧ i ≠ c))
    mkP5 a b c (r.getD 0 0) (r.getD 1 0)
  | 5 =>
    let w := (all5.find? (fun i => decide (σ i = i))).getD 0
    let a := (all5.find? (fun i => decide (i ≠ w))).getD 0
    mkP5 a (σ a) (σ (σ a)) (σ (σ (σ a))) w
  | 6 =>
    let a := σ 0; let b := σ a; let c := σ b; let d := σ c
    mkP5 0 a b c d

private def repS5Elem : Fin 7 → Equiv.Perm (Fin 5) :=
  ![mkP5 0 1 2 3 4, mkP5 1 0 2 3 4, mkP5 1 0 3 2 4, mkP5 1 2 0 3 4,
    mkP5 1 2 0 4 3, mkP5 1 2 3 0 4, mkP5 1 2 3 4 0]

private lemma S5_conj_repElem (σ : Equiv.Perm (Fin 5)) :
    ∃ g : Equiv.Perm (Fin 5), g * repS5Elem (ctype5 σ) * g⁻¹ = σ := by
  refine ⟨conjS5 σ, ?_⟩
  have h : ∀ x : Equiv.Perm (Fin 5), conjS5 x * repS5Elem (ctype5 x) * (conjS5 x)⁻¹ = x := by decide
  exact h σ

private lemma sgn_ctype5 (σ : Equiv.Perm (Fin 5)) :
    (Equiv.Perm.sign σ : ℤ) = ![(1 : ℤ), -1, 1, 1, -1, -1, 1] (ctype5 σ) := by
  obtain ⟨g, hg⟩ := S5_conj_repElem σ
  have h1 : Equiv.Perm.sign σ = Equiv.Perm.sign (repS5Elem (ctype5 σ)) := by
    conv_lhs => rw [← hg]
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign g), mul_assoc, mul_inv_cancel, mul_one]
  rw [h1]
  have h7 : ∀ c : Fin 7, (Equiv.Perm.sign (repS5Elem c) : ℤ) = ![(1 : ℤ), -1, 1, 1, -1, -1, 1] c := by decide
  exact h7 (ctype5 σ)

private lemma prod_conj3_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (a b c : Fin 5) :
    (B a c * B c b * B b a).re = (B a b * B b c * B c a).re := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have h : B a c * B c b * B b a = starRingEnd ℂ (B a b * B b c * B c a) := by
    simp only [map_mul, ← hHerm]; ring
  rw [h, Complex.conj_re]

private lemma prod_conj4_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (a b c d : Fin 5) :
    (B a d * B d c * B c b * B b a).re = (B a b * B b c * B c d * B d a).re := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have h : B a d * B d c * B c b * B b a = starRingEnd ℂ (B a b * B b c * B c d * B d a) := by
    simp only [map_mul, ← hHerm]; ring
  rw [h, Complex.conj_re]

private lemma prod_conj5_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (a b c d e : Fin 5) :
    (B a e * B e d * B d c * B c b * B b a).re = (B a b * B b c * B c d * B d e * B e a).re := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have h : B a e * B e d * B d c * B c b * B b a = starRingEnd ℂ (B a b * B b c * B c d * B d e * B e a) := by
    simp only [map_mul, ← hHerm]; ring
  rw [h, Complex.conj_re]

private lemma sum_C0_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hdiag : ∀ i, B i i = 1) :
    (∑ σ ∈ L_S5_0.toFinset, ∏ i : Fin 5, B i (σ i)).re = 1 := by
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.1]
  have h0 : mkP5 0 1 2 3 4 = 1 := by decide
  simp [L_S5_0, h0, hdiag]

private lemma sum_C1_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (∑ σ ∈ L_S5_1.toFinset, ∏ i : Fin 5, B i (σ i)).re = T2_5 B := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have hpair : ∀ i j, (B i j * B j i).re = yEntry B i j := fun i j => by
    rw [hHerm i j, Complex.mul_conj, Complex.ofReal_re]; rfl
  have hswap : ∀ (a b c d e : Fin 5) (h : Function.Bijective ![a, b, c, d, e]) (u v : Fin 5),
      (∀ x : Fin 5, mkP5 a b c d e x = if x = u then v else if x = v then u else x) → u ≠ v →
      (∏ i : Fin 5, B i (mkP5 a b c d e i)).re = yEntry B u v := by
    intro a b c d e _ u v hv huv
    have hmul : ∏ i : Fin 5, B i (mkP5 a b c d e i) = B u v * B v u := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have h1 : ∏ x ∈ (Finset.univ.erase u).erase v, B x (mkP5 a b c d e x) = 1 := by
        apply Finset.prod_eq_one; intro x hx
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hv x, ite_eq_right hxu, ite_eq_right hxv, hdiag]
      rw [h1, mul_one, hv u, ite_eq_left rfl, hv v, ite_eq_right huv.symm, ite_eq_left rfl]
    rw [hmul, hpair]
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.1]
  simp only [L_S5_1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, Complex.zero_re]
  rw [hswap 1 0 2 3 4 (by decide) 0 1 (by decide) (by decide),
      hswap 0 2 1 3 4 (by decide) 1 2 (by decide) (by decide),
      hswap 0 1 3 2 4 (by decide) 2 3 (by decide) (by decide),
      hswap 0 1 2 4 3 (by decide) 3 4 (by decide) (by decide),
      hswap 4 1 2 3 0 (by decide) 0 4 (by decide) (by decide),
      hswap 0 1 4 3 2 (by decide) 2 4 (by decide) (by decide),
      hswap 3 1 2 0 4 (by decide) 0 3 (by decide) (by decide),
      hswap 0 4 2 3 1 (by decide) 1 4 (by decide) (by decide),
      hswap 2 1 0 3 4 (by decide) 0 2 (by decide) (by decide),
      hswap 0 3 2 1 4 (by decide) 1 3 (by decide) (by decide)]
  unfold T2_5
  rw [sum_fin_ten]
  dsimp only [yOfB]; ring

private lemma sum_C2_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (∑ σ ∈ L_S5_2.toFinset, ∏ i : Fin 5, B i (σ i)).re = T22_5 B := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have hpair : ∀ i j, B i j * B j i = ((yEntry B i j : ℝ) : ℂ) := fun i j => by
    rw [hHerm i j, Complex.mul_conj]; rfl
  have hdswap : ∀ (σ : Equiv.Perm (Fin 5)) (u1 v1 u2 v2 w : Fin 5),
      u1 ≠ v1 → u1 ≠ u2 → u1 ≠ v2 → u1 ≠ w → v1 ≠ u2 → v1 ≠ v2 → v1 ≠ w → u2 ≠ v2 → u2 ≠ w → v2 ≠ w →
      σ u1 = v1 → σ v1 = u1 → σ u2 = v2 → σ v2 = u2 → σ w = w →
      (∏ i : Fin 5, B i (σ i)).re = yEntry B u1 v1 * yEntry B u2 v2 := by
    intro σ u1 v1 u2 v2 w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 s1 s2 s3 s4 s5
    have hprod : ∏ i : Fin 5, B i (σ i) = (B u1 v1 * B v1 u1) * (B u2 v2 * B v2 u2) := by
      have huniv : (Finset.univ : Finset (Fin 5)) = {u1, v1, u2, v2, w} := by
        symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
            Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
            Finset.card_insert_of_notMem (by simp [h8, h9]),
            Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]),
          Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]),
          Finset.prod_insert (by simp [h10]), Finset.prod_singleton, s1, s2, s3, s4, s5, hdiag]
      ring
    rw [hprod, hpair, hpair, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.2.1]
  simp only [L_S5_2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, Complex.zero_re]
  rw [hdswap (mkP5 1 0 4 3 2) 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 3 2 1 0 4) 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 0 4 3 2 1) 2 3 1 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 2 1 0 4 3) 3 4 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 4 3 2 1 0) 0 4 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 1 0 3 2 4) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 0 2 1 4 3) 1 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 4 1 3 2 0) 2 3 0 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 1 0 2 4 3) 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 4 2 1 3 0) 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 3 1 4 0 2) 2 4 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 3 4 2 0 1) 0 3 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 2 4 0 3 1) 1 4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 2 3 0 1 4) 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdswap (mkP5 0 3 4 1 2) 1 3 2 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  unfold T22_5 Mdiag_5 Mout_5 Min_5 yOfB
  ring

private lemma sum_C3_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (∑ σ ∈ L_S5_3.toFinset, ∏ i : Fin 5, B i (σ i)).re = T3_5 B := by
  have hcyc3 : ∀ (σ1 σ2 : Equiv.Perm (Fin 5)) (a b c d e : Fin 5),
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      σ1 a = b → σ1 b = c → σ1 c = a → σ1 d = d → σ1 e = e →
      σ2 a = c → σ2 c = b → σ2 b = a → σ2 d = d → σ2 e = e →
      (∏ i : Fin 5, B i (σ1 i)).re + (∏ i : Fin 5, B i (σ2 i)).re = T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
    intro σ1 σ2 a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 p1 p2 p3 p4 p5 q1 q2 q3 q4 q5
    have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, e} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
          Finset.card_insert_of_notMem (by simp [h8, h9]),
          Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
    have hP1 : ∏ i : Fin 5, B i (σ1 i) = B a b * B b c * B c a := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          p1, p2, p3, p4, p5, hdiag, hdiag]; ring
    have hP2 : ∏ i : Fin 5, B i (σ2 i) = B a c * B c b * B b a := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          q1, q2, q3, q4, q5, hdiag, hdiag]; ring
    rw [hP1, hP2, prod_conj3_re hB a b c]
    simp only [T3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [L_S5_3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, add_zero]
  have e012 := hcyc3 (mkP5 1 2 0 3 4) (mkP5 2 0 1 3 4) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e013 := hcyc3 (mkP5 1 3 2 0 4) (mkP5 3 0 2 1 4) 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e014 := hcyc3 (mkP5 1 4 2 3 0) (mkP5 4 0 2 3 1) 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e023 := hcyc3 (mkP5 2 1 3 0 4) (mkP5 3 1 0 2 4) 0 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e024 := hcyc3 (mkP5 2 1 4 3 0) (mkP5 4 1 0 3 2) 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e034 := hcyc3 (mkP5 3 1 2 4 0) (mkP5 4 1 2 0 3) 0 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e123 := hcyc3 (mkP5 0 2 3 1 4) (mkP5 0 3 1 2 4) 1 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e124 := hcyc3 (mkP5 0 2 4 3 1) (mkP5 0 4 1 3 2) 1 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e134 := hcyc3 (mkP5 0 3 2 4 1) (mkP5 0 4 2 1 3) 1 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e234 := hcyc3 (mkP5 0 1 3 4 2) (mkP5 0 1 4 2 3) 2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [T3_5]; linarith

private lemma sum_C4_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) :
    (∑ σ ∈ L_S5_4.toFinset, ∏ i : Fin 5, B i (σ i)).re = T23_5 B := by
  have hHerm : ∀ i j, B j i = starRingEnd ℂ (B i j) := fun i j => by
    have := congrFun (congrFun hB.eq j) i; simpa [Matrix.conjTranspose_apply] using this.symm
  have hpair : ∀ i j, B i j * B j i = ((yEntry B i j : ℝ) : ℂ) := fun i j => by
    rw [hHerm i j, Complex.mul_conj]; rfl
  have hcyc32 : ∀ (σ1 σ2 : Equiv.Perm (Fin 5)) (a b c d e : Fin 5),
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      σ1 a = b → σ1 b = c → σ1 c = a → σ1 d = e → σ1 e = d →
      σ2 a = c → σ2 c = b → σ2 b = a → σ2 d = e → σ2 e = d →
      (∏ i : Fin 5, B i (σ1 i)).re + (∏ i : Fin 5, B i (σ2 i)).re =
        yEntry B d e * T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
    intro σ1 σ2 a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 p1 p2 p3 p4 p5 q1 q2 q3 q4 q5
    have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, e} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
          Finset.card_insert_of_notMem (by simp [h8, h9]),
          Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
    have hP1 : ∏ i : Fin 5, B i (σ1 i) = ((yEntry B d e : ℝ) : ℂ) * (B a b * B b c * B c a) := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          p1, p2, p3, p4, p5, ← hpair d e]; ring
    have hP2 : ∏ i : Fin 5, B i (σ2 i) = ((yEntry B d e : ℝ) : ℂ) * (B a c * B c b * B b a) := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          q1, q2, q3, q4, q5, ← hpair d e]; ring
    have hre_mul : ∀ (r : ℝ) (z : ℂ), (((r : ℝ) : ℂ) * z).re = r * z.re := fun r z => by
      simp [Complex.mul_re]
    rw [hP1, hP2, hre_mul, hre_mul, prod_conj3_re hB a b c]
    simp only [T3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [L_S5_4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, add_zero]
  have e012 := hcyc32 (mkP5 1 2 0 4 3) (mkP5 2 0 1 4 3) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e013 := hcyc32 (mkP5 1 3 4 0 2) (mkP5 3 0 4 1 2) 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e014 := hcyc32 (mkP5 1 4 3 2 0) (mkP5 4 0 3 2 1) 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e023 := hcyc32 (mkP5 2 4 3 0 1) (mkP5 3 4 0 2 1) 0 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e024 := hcyc32 (mkP5 2 3 4 1 0) (mkP5 4 3 0 1 2) 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e034 := hcyc32 (mkP5 3 2 1 4 0) (mkP5 4 2 1 0 3) 0 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e123 := hcyc32 (mkP5 4 2 3 1 0) (mkP5 4 3 1 2 0) 1 2 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e124 := hcyc32 (mkP5 3 2 4 0 1) (mkP5 3 4 1 0 2) 1 2 4 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e134 := hcyc32 (mkP5 2 3 0 4 1) (mkP5 2 4 0 1 3) 1 3 4 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e234 := hcyc32 (mkP5 1 0 3 4 2) (mkP5 1 0 4 2 3) 2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [T23_5]; linarith

private lemma sum_C5_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (∑ σ ∈ L_S5_5.toFinset, ∏ i : Fin 5, B i (σ i)).re = T4_5 B := by
  have hcyc4 : ∀ (σ1 σ2 : Equiv.Perm (Fin 5)) (a b c d f : Fin 5),
      a ≠ b → a ≠ c → a ≠ d → a ≠ f → b ≠ c → b ≠ d → b ≠ f → c ≠ d → c ≠ f → d ≠ f →
      σ1 a = b → σ1 b = c → σ1 c = d → σ1 d = a → σ1 f = f →
      σ2 a = d → σ2 d = c → σ2 c = b → σ2 b = a → σ2 f = f →
      (∏ i : Fin 5, B i (σ1 i)).re + (∏ i : Fin 5, B i (σ2 i)).re =
        2 * (B a b * B b c * B c d * B d a).re := by
    intro σ1 σ2 a b c d f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 p1 p2 p3 p4 p5 q1 q2 q3 q4 q5
    have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, f} := by
      symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
          Finset.card_insert_of_notMem (by simp [h8, h9]),
          Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
    have hP1 : ∏ i : Fin 5, B i (σ1 i) = B a b * B b c * B c d * B d a := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          p1, p2, p3, p4, p5, hdiag]; ring
    have hP2 : ∏ i : Fin 5, B i (σ2 i) = B a d * B d c * B c b * B b a := by
      rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
          Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
          q1, q2, q3, q4, q5, hdiag]; ring
    rw [hP1, hP2, prod_conj4_re hB a b c d]; ring
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [L_S5_5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, add_zero]
  have k0a := hcyc4 (mkP5 0 2 3 4 1) (mkP5 0 4 1 2 3) 1 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k0b := hcyc4 (mkP5 0 2 4 1 3) (mkP5 0 3 1 4 2) 1 2 4 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k0c := hcyc4 (mkP5 0 3 4 2 1) (mkP5 0 4 3 1 2) 1 3 2 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k1a := hcyc4 (mkP5 2 1 3 4 0) (mkP5 4 1 0 2 3) 0 2 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k1b := hcyc4 (mkP5 2 1 4 0 3) (mkP5 3 1 0 4 2) 0 2 4 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k1c := hcyc4 (mkP5 3 1 4 2 0) (mkP5 4 1 3 0 2) 0 3 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k2a := hcyc4 (mkP5 1 3 2 4 0) (mkP5 4 0 2 1 3) 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k2b := hcyc4 (mkP5 1 4 2 0 3) (mkP5 3 0 2 4 1) 0 1 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k2c := hcyc4 (mkP5 3 4 2 1 0) (mkP5 4 3 2 0 1) 0 3 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3a := hcyc4 (mkP5 1 2 4 3 0) (mkP5 4 0 1 3 2) 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3b := hcyc4 (mkP5 1 4 0 3 2) (mkP5 2 0 4 3 1) 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3c := hcyc4 (mkP5 2 4 1 3 0) (mkP5 4 2 0 3 1) 0 2 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k4a := hcyc4 (mkP5 1 2 3 0 4) (mkP5 3 0 1 2 4) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k4b := hcyc4 (mkP5 1 3 0 2 4) (mkP5 2 0 3 1 4) 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k4c := hcyc4 (mkP5 2 3 1 0 4) (mkP5 3 2 0 1 4) 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT4 : T4_5 B =
      T4_4 (B.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove) +
      T4_4 (B.submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove) +
      T4_4 (B.submatrix (2 : Fin 5).succAbove (2 : Fin 5).succAbove) +
      T4_4 (B.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove) +
      T4_4 (B.submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove) := by
    unfold T4_5; rw [Fin.sum_univ_five]
  rw [hT4]
  simp only [T4_4, Matrix.submatrix_apply,
    show (0 : Fin 5).succAbove 0 = 1 from rfl, show (0 : Fin 5).succAbove 1 = 2 from rfl,
    show (0 : Fin 5).succAbove 2 = 3 from rfl, show (0 : Fin 5).succAbove 3 = 4 from rfl,
    show (1 : Fin 5).succAbove 0 = 0 from rfl, show (1 : Fin 5).succAbove 1 = 2 from rfl,
    show (1 : Fin 5).succAbove 2 = 3 from rfl, show (1 : Fin 5).succAbove 3 = 4 from rfl,
    show (2 : Fin 5).succAbove 0 = 0 from rfl, show (2 : Fin 5).succAbove 1 = 1 from rfl,
    show (2 : Fin 5).succAbove 2 = 3 from rfl, show (2 : Fin 5).succAbove 3 = 4 from rfl,
    show (3 : Fin 5).succAbove 0 = 0 from rfl, show (3 : Fin 5).succAbove 1 = 1 from rfl,
    show (3 : Fin 5).succAbove 2 = 2 from rfl, show (3 : Fin 5).succAbove 3 = 4 from rfl,
    show (4 : Fin 5).succAbove 0 = 0 from rfl, show (4 : Fin 5).succAbove 1 = 1 from rfl,
    show (4 : Fin 5).succAbove 2 = 2 from rfl, show (4 : Fin 5).succAbove 3 = 3 from rfl]
  linarith

private lemma prod_cyc5_pair_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian)
    (σ1 σ2 : Equiv.Perm (Fin 5)) (a b c d e : Fin 5)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : b ≠ c)
    (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e)
    (p1 : σ1 a = b) (p2 : σ1 b = c) (p3 : σ1 c = d) (p4 : σ1 d = e) (p5 : σ1 e = a)
    (q1 : σ2 a = e) (q2 : σ2 e = d) (q3 : σ2 d = c) (q4 : σ2 c = b) (q5 : σ2 b = a) :
    (∏ i : Fin 5, B i (σ1 i)).re + (∏ i : Fin 5, B i (σ2 i)).re =
      2 * (B a b * B b c * B c d * B d e * B e a).re := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, e} := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, h4]),
        Finset.card_insert_of_notMem (by simp [h5, h6, h7]),
        Finset.card_insert_of_notMem (by simp [h8, h9]),
        Finset.card_insert_of_notMem (by simp [h10]), Finset.card_singleton]; simp
  have hP1 : ∏ i : Fin 5, B i (σ1 i) = B a b * B b c * B c d * B d e * B e a := by
    rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
        Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
        p1, p2, p3, p4, p5]; ring
  have hP2 : ∏ i : Fin 5, B i (σ2 i) = B a e * B e d * B d c * B c b * B b a := by
    rw [huniv, Finset.prod_insert (by simp [h1, h2, h3, h4]), Finset.prod_insert (by simp [h5, h6, h7]),
        Finset.prod_insert (by simp [h8, h9]), Finset.prod_insert (by simp [h10]), Finset.prod_singleton,
        q1, q2, q3, q4, q5]; ring
  rw [hP1, hP2, prod_conj5_re hB a b c d e]; ring

private lemma sum_C6_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) :
    (∑ σ ∈ L_S5_6.toFinset, ∏ i : Fin 5, B i (σ i)).re = T5_a B := by
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  simp only [L_S5_6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, add_zero]
  have p1 := prod_cyc5_pair_re hB (mkP5 1 2 3 4 0) (mkP5 4 0 1 2 3) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p2 := prod_cyc5_pair_re hB (mkP5 1 3 0 4 2) (mkP5 2 0 4 1 3) 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p3 := prod_cyc5_pair_re hB (mkP5 1 4 3 0 2) (mkP5 3 0 4 2 1) 0 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p4 := prod_cyc5_pair_re hB (mkP5 2 4 1 0 3) (mkP5 3 2 0 4 1) 0 2 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p5 := prod_cyc5_pair_re hB (mkP5 2 4 3 1 0) (mkP5 4 3 0 2 1) 0 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p6 := prod_cyc5_pair_re hB (mkP5 3 2 4 1 0) (mkP5 4 3 1 0 2) 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [T5_a]; linarith

private lemma sum_C7_re {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) :
    (∑ σ ∈ L_S5_7.toFinset, ∏ i : Fin 5, B i (σ i)).re = T5_b B := by
  rw [List.sum_toFinset _ S5_class_filter_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  simp only [L_S5_7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Complex.add_re, add_zero]
  have p1 := prod_cyc5_pair_re hB (mkP5 1 2 4 0 3) (mkP5 3 0 1 4 2) 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p2 := prod_cyc5_pair_re hB (mkP5 1 3 4 2 0) (mkP5 4 0 3 1 2) 0 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p3 := prod_cyc5_pair_re hB (mkP5 1 4 0 2 3) (mkP5 2 0 3 4 1) 0 1 4 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p4 := prod_cyc5_pair_re hB (mkP5 2 3 1 4 0) (mkP5 4 2 0 1 3) 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p5 := prod_cyc5_pair_re hB (mkP5 2 3 4 0 1) (mkP5 3 4 0 1 2) 0 2 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p6 := prod_cyc5_pair_re hB (mkP5 3 4 1 2 0) (mkP5 4 2 3 0 1) 0 3 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [T5_b]; linarith

/-- Universal real `A_5`-refined class-function expansion on a `5 × 5` Hermitian correlation matrix `B`. -/
theorem sum_S5_A5_class_corr {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) (w : Fin 8 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 5), ((w (ctype5A5 σ) : ℝ) : ℂ) * ∏ i : Fin 5, B i (σ i)).re =
      w 0 + w 1 * T2_5 B + w 2 * T22_5 B + w 3 * T3_5 B + w 4 * T23_5 B +
      w 5 * T4_5 B + w 6 * T5_a B + w 7 * T5_b B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ctype5A5) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Complex.re_sum, Fin.sum_univ_eight]
  have hfib : ∀ k : Fin 8,
      (∑ σ ∈ Finset.univ.filter (fun σ => ctype5A5 σ = k),
          ((w (ctype5A5 σ) : ℝ) : ℂ) * ∏ i : Fin 5, B i (σ i)).re =
        w k * (∑ σ ∈ Finset.univ.filter (fun σ => ctype5A5 σ = k), ∏ i : Fin 5, B i (σ i)).re := by
    intro k
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ => ctype5A5 σ = k),
          ((w (ctype5A5 σ) : ℝ) : ℂ) * ∏ i : Fin 5, B i (σ i) =
        ((w k : ℝ) : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ => ctype5A5 σ = k), ∏ i : Fin 5, B i (σ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    rw [hcongr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hfib]
  rw [S5_class_filter_eq.1, S5_class_filter_eq.2.1, S5_class_filter_eq.2.2.1, S5_class_filter_eq.2.2.2.1,
      S5_class_filter_eq.2.2.2.2.1, S5_class_filter_eq.2.2.2.2.2.1, S5_class_filter_eq.2.2.2.2.2.2.1,
      S5_class_filter_eq.2.2.2.2.2.2.2.1]
  rw [sum_C0_re hdiag, sum_C1_re hB hdiag, sum_C2_re hB hdiag, sum_C3_re hB hdiag,
      sum_C4_re hB, sum_C5_re hB hdiag, sum_C6_re hB, sum_C7_re hB]
  ring

/-- Universal `S_5` real class-function expansion on a `5 × 5` correlation matrix `B`. -/
theorem sum_S5_class_corr {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) (w : Fin 7 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 5), ((w (ctype5 σ) : ℝ) : ℂ) * ∏ i : Fin 5, B i (σ i)).re =
      w 0 + w 1 * T2_5 B + w 2 * T22_5 B + w 3 * T3_5 B + w 4 * T23_5 B +
      w 5 * T4_5 B + w 6 * T5_5 B := by
  let w8 : Fin 8 → ℝ := ![w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 6]
  have hw : ∀ σ : Equiv.Perm (Fin 5), w (ctype5 σ) = w8 (ctype5A5 σ) := fun σ => by
    unfold ctype5 w8; generalize ctype5A5 σ = c; fin_cases c <;> rfl
  simp_rw [hw]
  rw [sum_S5_A5_class_corr hB hdiag w8]
  dsimp only [w8, T5_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma permanent_fin5_corr {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (permanent B).re = 1 + T2_5 B + T22_5 B + T3_5 B + T23_5 B + T4_5 B + T5_5 B := by
  have h := sum_S5_class_corr hB hdiag ![1, 1, 1, 1, 1, 1, 1]
  have hone : ∀ c : Fin 7, (![(1 : ℝ), 1, 1, 1, 1, 1, 1] c : ℂ) = 1 := by intro c; fin_cases c <;> rfl
  simp_rw [hone, one_mul] at h
  simpa [permanent] using h

lemma det_fin5_corr {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1) :
    (B.det).re = 1 - T2_5 B + T22_5 B + T3_5 B - T23_5 B - T4_5 B + T5_5 B := by
  have h := sum_S5_class_corr hB hdiag ![1, -1, 1, 1, -1, -1, 1]
  have hsgn : ∀ σ : Equiv.Perm (Fin 5), ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ((![(1 : ℝ), -1, 1, 1, -1, -1, 1] (ctype5 σ) : ℝ) : ℂ) := by
    intro σ
    rw [sgn_ctype5 σ]; generalize ctype5 σ = c; fin_cases c <;> norm_num
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hrew : ∑ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ • ∏ i : Fin 5, B.transpose (σ i) i =
      ∑ σ : Equiv.Perm (Fin 5), ((![(1 : ℝ), -1, 1, 1, -1, -1, 1] (ctype5 σ) : ℝ) : ℂ) * ∏ i : Fin 5, B i (σ i) := by
    apply Finset.sum_congr rfl; intro σ _; rw [Units.smul_def, zsmul_eq_mul, hsgn σ]; rfl
  rw [hrew, h]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-! #### 2. All 7 Explicit Functorial Pure-`ℤ` Matrix Representations of `S_5` -/

/-- `4 × 4` integer matrix for `[4, 1]` on basis `e_i - e_4` (`i : Fin 4`). -/
def stdMat5Z (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j =>
    (if σ (Fin.castSucc j) = Fin.castSucc i then 1 else 0) -
    (if σ 4 = Fin.castSucc i then 1 else 0)

private lemma stdMat5Z_one : stdMat5Z 1 = 1 := by
  ext i j; simp only [stdMat5Z, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
  have h4 : (4 : Fin 5) ≠ Fin.castSucc i := fun h => by have := congrArg Fin.val h; simp at this; omega
  simp [h4, Fin.castSucc_inj, eq_comm]

private lemma stdMat5Z_mul (σ τ : Equiv.Perm (Fin 5)) :
    stdMat5Z (σ * τ) = stdMat5Z σ * stdMat5Z τ := by
  ext i j
  simp only [Matrix.mul_apply, stdMat5Z, Equiv.Perm.mul_apply]
  have hsum_single : ∀ (x : Fin 5),
      ∑ k : Fin 4,
        ((if σ (Fin.castSucc k) = Fin.castSucc i then (1 : ℤ) else 0) -
         (if σ 4 = Fin.castSucc i then 1 else 0)) *
        (if x = Fin.castSucc k then 1 else 0) =
      (if σ x = Fin.castSucc i then 1 else 0) - (if σ 4 = Fin.castSucc i then 1 else 0) := by
    intro x
    by_cases hx : x = 4
    · subst hx
      have hne : ∀ k : Fin 4, (4 : Fin 5) ≠ Fin.castSucc k := fun k h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · have hxlt : x.val < 4 := by
        have hne4 : x.val ≠ 4 := fun h => hx (Fin.ext h)
        have := x.isLt; omega
      let k0 : Fin 4 := ⟨x.val, hxlt⟩
      have hkx : Fin.castSucc k0 = x := Fin.ext rfl
      rw [Finset.sum_eq_single k0]
      · simp [hkx]
      · intro k _ hkne
        have : x ≠ Fin.castSucc k := fun h => hkne (Fin.ext (by have := congrArg Fin.val h; simpa [k0] using this.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k0) h
  have hsplit : ∑ k : Fin 4,
      ((if σ (Fin.castSucc k) = Fin.castSucc i then (1 : ℤ) else 0) - (if σ 4 = Fin.castSucc i then 1 else 0)) *
      ((if τ (Fin.castSucc j) = Fin.castSucc k then 1 else 0) - (if τ 4 = Fin.castSucc k then 1 else 0)) =
      (∑ k : Fin 4, ((if σ (Fin.castSucc k) = Fin.castSucc i then (1 : ℤ) else 0) - (if σ 4 = Fin.castSucc i then 1 else 0)) *
        (if τ (Fin.castSucc j) = Fin.castSucc k then 1 else 0)) -
      (∑ k : Fin 4, ((if σ (Fin.castSucc k) = Fin.castSucc i then (1 : ℤ) else 0) - (if σ 4 = Fin.castSucc i then 1 else 0)) *
        (if τ 4 = Fin.castSucc k then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hsplit, hsum_single (τ (Fin.castSucc j)), hsum_single (τ 4), sub_sub_sub_cancel_right]
  congr 1

/-- Exterior square `Λ²(M)` of a `4 × 4` matrix (`6 × 6`, indexed by the 6 ordered pairs `0 ≤ a < b < 4`). -/
def pair4 (r : Fin 6) : Fin 4 × Fin 4 :=
  match r with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

def extSq4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  fun r c =>
    let (a, b) := pair4 r
    let (u, v) := pair4 c
    M a u * M b v - M a v * M b u

lemma extSq4_one {R : Type*} [CommRing R] : extSq4 (1 : Matrix (Fin 4) (Fin 4) R) = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [extSq4, pair4, Matrix.one_apply]

/-- Universal Cauchy-Binet identity `Λ²(A * B) = Λ²(A) * Λ²(B)` for `4 × 4` matrices. -/
lemma extSq4_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R) :
    extSq4 (A * B) = extSq4 A * extSq4 B := by
  ext r c
  simp only [extSq4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_six, pair4]
  fin_cases r <;> fin_cases c <;> dsimp <;> ring

/-- Unordered pairs of `Fin 5` (`Fin 10`), matching our `[3, 2]` kernel basis `ker(B_inc)`. -/
def pair5 (k : Fin 10) : Fin 5 × Fin 5 :=
  match k with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

def pair5Idx (u v : Fin 5) : Fin 10 :=
  let a := min u.val v.val; let b := max u.val v.val
  if a = 0 ∧ b = 1 then 0 else if a = 0 ∧ b = 2 then 1 else if a = 0 ∧ b = 3 then 2
  else if a = 0 ∧ b = 4 then 3 else if a = 1 ∧ b = 2 then 4 else if a = 1 ∧ b = 3 then 5
  else if a = 1 ∧ b = 4 then 6 else if a = 2 ∧ b = 3 then 7 else if a = 2 ∧ b = 4 then 8 else 9

def permEdge5 (σ : Equiv.Perm (Fin 5)) (k : Fin 10) : Fin 10 :=
  pair5Idx (σ (pair5 k).1) (σ (pair5 k).2)

private lemma permEdge5_one (k : Fin 10) : permEdge5 1 k = k := by revert k; decide

private lemma permEdge5_mul (σ τ : Equiv.Perm (Fin 5)) (k : Fin 10) :
    permEdge5 (σ * τ) k = permEdge5 σ (permEdge5 τ k) := by
  have hpair : ∀ (x y : Fin 5), x ≠ y →
      (pair5 (pair5Idx x y) = (x, y) ∨ pair5 (pair5Idx x y) = (y, x)) := by decide
  have hsymm : ∀ (x y : Fin 5), pair5Idx x y = pair5Idx y x := by decide
  have hne : (pair5 k).1 ≠ (pair5 k).2 := by revert k; decide
  have hne' : τ (pair5 k).1 ≠ τ (pair5 k).2 := fun h => hne (τ.injective h)
  rcases hpair (τ (pair5 k).1) (τ (pair5 k).2) hne' with h | h
  · simp [permEdge5, Equiv.Perm.mul_apply, h]
  · simp [permEdge5, Equiv.Perm.mul_apply, h, hsymm]

def permMat10Z (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun i j => if i = permEdge5 σ j then 1 else 0

private lemma permMat10Z_one : permMat10Z 1 = 1 := by
  ext i j; simp [permMat10Z, permEdge5_one, Matrix.one_apply]

private lemma permMat10Z_mul (σ τ : Equiv.Perm (Fin 5)) :
    permMat10Z (σ * τ) = permMat10Z σ * permMat10Z τ := by
  ext i j
  simp only [Matrix.mul_apply, permMat10Z, permEdge5_mul]
  rw [Finset.sum_eq_single (permEdge5 τ j)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Vertex-edge incidence matrix `B_inc : 5 × 10`, projection `P32 : 5 × 10`, basis `Q32 : 10 × 5`,
and integer cofactor `R32_2 : 10 × 5` satisfying `2 • Q32 * P32 + R32_2 * B_inc = 2 • 1` and `B_inc * Q32 = 0`. -/
def B_incZ : Matrix (Fin 5) (Fin 10) ℤ :=
  fun v k => if v = (pair5 k).1 ∨ v = (pair5 k).2 then 1 else 0

def P32Z : Matrix (Fin 5) (Fin 10) ℤ :=
  fun i j => if i.val + 5 = j.val then 1 else 0

def Q32Z : Matrix (Fin 10) (Fin 5) ℤ :=
  Matrix.of ![
    ![ 0,  0,  1,  1,  1],
    ![ 1,  1,  0,  0,  1],
    ![-1,  0, -1,  0, -1],
    ![ 0, -1,  0, -1, -1],
    ![-1, -1, -1, -1, -1],
    ![ 1,  0,  0,  0,  0],
    ![ 0,  1,  0,  0,  0],
    ![ 0,  0,  1,  0,  0],
    ![ 0,  0,  0,  1,  0],
    ![ 0,  0,  0,  0,  1]]

def R32_2Z : Matrix (Fin 10) (Fin 5) ℤ :=
  Matrix.of ![
    ![ 1,  1, -1, -1, -1],
    ![ 1, -1,  1, -1, -1],
    ![ 0,  0,  0,  2,  0],
    ![ 0,  0,  0,  0,  2],
    ![-1,  1,  1,  1,  1],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0]]

private lemma P32_Q32_eq_one : P32Z * Q32Z = 1 := by decide
private lemma B_inc_Q32_eq_zero : B_incZ * Q32Z = 0 := by decide
private lemma two_QP_add_RB : (2 : ℤ) • (Q32Z * P32Z) + R32_2Z * B_incZ = (2 : ℤ) • 1 := by decide

private lemma B_inc_intertwine (σ : Equiv.Perm (Fin 5)) :
    B_incZ * permMat10Z σ = Matrix.of (fun u v => if u = σ v then (1 : ℤ) else 0) * B_incZ := by
  ext u k
  simp only [Matrix.mul_apply, permMat10Z, Matrix.of_apply]
  rw [Finset.sum_eq_single (permEdge5 σ k)]
  · rw [Finset.sum_eq_single (σ⁻¹ u)]
    · simp only [↓reduceIte, mul_one, B_incZ]
      have hpair : ∀ (x y : Fin 5), x ≠ y →
          (pair5 (pair5Idx x y) = (x, y) ∨ pair5 (pair5Idx x y) = (y, x)) := by decide
      have h0 : ∀ j : Fin 10, (pair5 j).1 ≠ (pair5 j).2 := by decide
      have hne : σ (pair5 k).1 ≠ σ (pair5 k).2 := fun h => h0 k (σ.injective h)
      rcases hpair (σ (pair5 k).1) (σ (pair5 k).2) hne with h | h <;>
      · simp only [permEdge5, h]
        have heq : (u = σ (pair5 k).1 ∨ u = σ (pair5 k).2) ↔ (σ⁻¹ u = (pair5 k).1 ∨ σ⁻¹ u = (pair5 k).2) := by
          constructor <;> rintro (h' | h')
          · left; rw [h']; simp
          · right; rw [h']; simp
          · left; rw [← h']; simp
          · right; rw [← h']; simp
        by_cases hc : u = σ (pair5 k).1 ∨ u = σ (pair5 k).2
        · have hc' := heq.mp hc; rcases hc with h1 | h1 <;> simp [h1]
        · have hc' : ¬ (σ.symm u = (pair5 k).1 ∨ σ.symm u = (pair5 k).2) := fun h => hc (heq.mpr h)
          push Not at hc hc'; simp [hc.1, hc.2, hc'.1, hc'.2]
    · intro v _ hv
      have hne : u ≠ σ v := fun h => hv (by rw [h]; simp)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `5 × 5` pure-`ℤ` matrix representation `[3, 2]` of `S_5`. -/
def mat32Z (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) ℤ :=
  P32Z * permMat10Z σ * Q32Z

private lemma mat32Z_intertwine (σ : Equiv.Perm (Fin 5)) :
    permMat10Z σ * Q32Z = Q32Z * mat32Z σ := by
  have hBQ : B_incZ * (permMat10Z σ * Q32Z) = 0 := by
    rw [← Matrix.mul_assoc, B_inc_intertwine σ, Matrix.mul_assoc, B_inc_Q32_eq_zero, Matrix.mul_zero]
  have h2 : (2 : ℤ) • (permMat10Z σ * Q32Z) = (2 : ℤ) • (Q32Z * mat32Z σ) := by
    calc (2 : ℤ) • (permMat10Z σ * Q32Z)
        = ((2 : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) * (permMat10Z σ * Q32Z) := by
            rw [Matrix.smul_mul, Matrix.one_mul]
      _ = ((2 : ℤ) • (Q32Z * P32Z) + R32_2Z * B_incZ) * (permMat10Z σ * Q32Z) := by rw [two_QP_add_RB]
      _ = (2 : ℤ) • (Q32Z * (P32Z * permMat10Z σ * Q32Z)) + R32_2Z * (B_incZ * (permMat10Z σ * Q32Z)) := by
            simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (2 : ℤ) • (Q32Z * mat32Z σ) := by rw [hBQ, Matrix.mul_zero, add_zero]; rfl
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

private lemma mat32Z_one : mat32Z 1 = 1 := by
  simp [mat32Z, permMat10Z_one, P32_Q32_eq_one]

private lemma mat32Z_mul (σ τ : Equiv.Perm (Fin 5)) : mat32Z (σ * τ) = mat32Z σ * mat32Z τ := by
  unfold mat32Z
  rw [permMat10Z_mul, Matrix.mul_assoc P32Z, Matrix.mul_assoc (permMat10Z σ), mat32Z_intertwine τ]
  simp only [mat32Z, Matrix.mul_assoc]

/-- The 7 irreducible matrix representations of `S_5` (`⊤ : Subgroup (Equiv.Perm (Fin 5))`). -/
def repS5_5 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (Matrix.one_mul 1).symm

def repS5_11111 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun σ := (((Equiv.Perm.sign σ.1 : ℤ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  map_one' := by simp
  map_mul' σ τ := by simp [smul_smul, mul_comm]

def repS5_41 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 4) (Fin 4) ℂ where
  toFun σ := (stdMat5Z σ.1).map (Int.cast : ℤ → ℂ)
  map_one' := by
    have : (1 : (⊤ : Subgroup (Equiv.Perm (Fin 5)))).1 = 1 := rfl
    rw [this, stdMat5Z_one]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  map_mul' σ τ := by
    change (stdMat5Z (σ.1 * τ.1)).map (Int.cast : ℤ → ℂ) = _
    rw [stdMat5Z_mul]; ext i j; simp [Matrix.mul_apply]

def repS5_2111 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 4) (Fin 4) ℂ where
  toFun σ := (((Equiv.Perm.sign σ.1 : ℤ) : ℂ)) • ((stdMat5Z σ.1).map (Int.cast : ℤ → ℂ))
  map_one' := by
    simp only [Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, one_smul]
    exact repS5_41.map_one
  map_mul' σ τ := by
    have hm := repS5_41.map_mul σ τ
    simp only [repS5_41, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul] at hm
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul, hm,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

def repS5_311 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 6) (Fin 6) ℂ where
  toFun σ := (extSq4 (stdMat5Z σ.1)).map (Int.cast : ℤ → ℂ)
  map_one' := by
    have : (1 : (⊤ : Subgroup (Equiv.Perm (Fin 5)))).1 = 1 := rfl
    rw [this, stdMat5Z_one, extSq4_one]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  map_mul' σ τ := by
    change (extSq4 (stdMat5Z (σ.1 * τ.1))).map (Int.cast : ℤ → ℂ) = _
    rw [stdMat5Z_mul, extSq4_mul]; ext i j; simp [Matrix.mul_apply]

def repS5_32 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 5) (Fin 5) ℂ where
  toFun σ := (mat32Z σ.1).map (Int.cast : ℤ → ℂ)
  map_one' := by
    have : (1 : (⊤ : Subgroup (Equiv.Perm (Fin 5)))).1 = 1 := rfl
    rw [this, mat32Z_one]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  map_mul' σ τ := by
    change (mat32Z (σ.1 * τ.1)).map (Int.cast : ℤ → ℂ) = _
    rw [mat32Z_mul]; ext i j; simp [Matrix.mul_apply]

def repS5_221 : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin 5) (Fin 5) ℂ where
  toFun σ := (((Equiv.Perm.sign σ.1 : ℤ) : ℂ)) • ((mat32Z σ.1).map (Int.cast : ℤ → ℂ))
  map_one' := by
    simp only [Subgroup.coe_one, map_one, Units.val_one, Int.cast_one, one_smul]
    exact repS5_32.map_one
  map_mul' σ τ := by
    have hm := repS5_32.map_mul σ τ
    simp only [repS5_32, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul] at hm
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul, hm,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

-- Conjugacy-invariant 7-case trace formulas (instant — only evaluates 7 concrete matrices, not 120!)
private lemma trace_conj_hom {n : ℕ} (M : Equiv.Perm (Fin 5) → Matrix (Fin n) (Fin n) ℤ)
    (h1 : M 1 = 1) (hmul : ∀ a b, M (a * b) = M a * M b) (g r : Equiv.Perm (Fin 5)) :
    (M (g * r * g⁻¹)).trace = (M r).trace := by
  rw [hmul, hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hmul, inv_mul_cancel, h1, Matrix.one_mul]

private lemma tr_stdMat5Z (σ : Equiv.Perm (Fin 5)) :
    (stdMat5Z σ).trace = ![(4 : ℤ), 2, 0, 1, -1, 0, -1] (ctype5 σ) := by
  obtain ⟨g, hg⟩ := S5_conj_repElem σ
  conv_lhs => rw [← hg]
  rw [trace_conj_hom stdMat5Z stdMat5Z_one stdMat5Z_mul]
  have h7 : ∀ c : Fin 7, (stdMat5Z (repS5Elem c)).trace = ![(4 : ℤ), 2, 0, 1, -1, 0, -1] c := by decide
  exact h7 (ctype5 σ)

private lemma tr_extSq4_stdMat5Z (σ : Equiv.Perm (Fin 5)) :
    (extSq4 (stdMat5Z σ)).trace = ![(6 : ℤ), 0, -2, 0, 0, 0, 1] (ctype5 σ) := by
  obtain ⟨g, hg⟩ := S5_conj_repElem σ
  conv_lhs => rw [← hg]
  rw [trace_conj_hom (fun x => extSq4 (stdMat5Z x)) (by rw [stdMat5Z_one, extSq4_one])
      (fun a b => by rw [stdMat5Z_mul, extSq4_mul])]
  have h7 : ∀ c : Fin 7, (extSq4 (stdMat5Z (repS5Elem c))).trace = ![(6 : ℤ), 0, -2, 0, 0, 0, 1] c := by decide
  exact h7 (ctype5 σ)

private lemma tr_mat32Z (σ : Equiv.Perm (Fin 5)) :
    (mat32Z σ).trace = ![(5 : ℤ), 1, 1, -1, 1, -1, 0] (ctype5 σ) := by
  obtain ⟨g, hg⟩ := S5_conj_repElem σ
  conv_lhs => rw [← hg]
  rw [trace_conj_hom mat32Z mat32Z_one mat32Z_mul]
  have h7 : ∀ c : Fin 7, (mat32Z (repS5Elem c)).trace = ![(5 : ℤ), 1, 1, -1, 1, -1, 0] c := by decide
  exact h7 (ctype5 σ)

lemma repChar_S5_5 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_5 σ = ((![(1 : ℝ), 1, 1, 1, 1, 1, 1] (ctype5 σ.1) : ℝ) : ℂ) := by
  simp only [repChar, repS5_5, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
  generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S5_11111 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_11111 σ = ((![(1 : ℝ), -1, 1, 1, -1, -1, 1] (ctype5 σ.1) : ℝ) : ℂ) := by
  simp only [repChar, repS5_11111, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one, sgn_ctype5]
  generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S5_41 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_41 σ = ((![(4 : ℝ), 2, 0, 1, -1, 0, -1] (ctype5 σ.1) : ℝ) : ℂ) := by
  have h : repChar repS5_41 σ = (((stdMat5Z σ.1).trace : ℤ) : ℂ) := by simp [repChar, repS5_41, Matrix.trace]
  rw [h, tr_stdMat5Z]; generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S5_2111 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_2111 σ = ((![(4 : ℝ), -2, 0, 1, 1, 0, -1] (ctype5 σ.1) : ℝ) : ℂ) := by
  have h : repChar repS5_2111 σ = ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) * (((stdMat5Z σ.1).trace : ℤ) : ℂ) := by
    simp [repChar, repS5_2111, Matrix.trace, ← Finset.mul_sum]
  rw [h, sgn_ctype5, tr_stdMat5Z]; generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S5_311 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_311 σ = ((![(6 : ℝ), 0, -2, 0, 0, 0, 1] (ctype5 σ.1) : ℝ) : ℂ) := by
  have h : repChar repS5_311 σ = (((extSq4 (stdMat5Z σ.1)).trace : ℤ) : ℂ) := by simp [repChar, repS5_311, Matrix.trace]
  rw [h, tr_extSq4_stdMat5Z]; generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S5_32 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_32 σ = ((![(5 : ℝ), 1, 1, -1, 1, -1, 0] (ctype5 σ.1) : ℝ) : ℂ) := by
  have h : repChar repS5_32 σ = (((mat32Z σ.1).trace : ℤ) : ℂ) := by simp [repChar, repS5_32, Matrix.trace]
  rw [h, tr_mat32Z]; generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

lemma repChar_S5_221 (σ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) :
    repChar repS5_221 σ = ((![(5 : ℝ), -1, 1, -1, -1, 1, 0] (ctype5 σ.1) : ℝ) : ℂ) := by
  have h : repChar repS5_221 σ = ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) * (((mat32Z σ.1).trace : ℤ) : ℂ) := by
    simp [repChar, repS5_221, Matrix.trace, ← Finset.mul_sum]
  rw [h, sgn_ctype5, tr_mat32Z]; generalize ctype5 σ.1 = c; fin_cases c <;> norm_num

/-- Helper: evaluate any `S_5` immanant of a class-function character via `sum_S5_class_corr`. -/
lemma immanant_S5_class_corr {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.IsHermitian) (hdiag : ∀ i, B i i = 1)
    (χ : (⊤ : Subgroup (Equiv.Perm (Fin 5))) → ℂ) (w : Fin 7 → ℝ)
    (hχ : ∀ σ, χ σ = ((w (ctype5 σ.1) : ℝ) : ℂ)) :
    (immanant ⊤ χ B).re =
      w 0 + w 1 * T2_5 B + w 2 * T22_5 B + w 3 * T3_5 B + w 4 * T23_5 B + w 5 * T4_5 B + w 6 * T5_5 B := by
  unfold immanant
  let e : (⊤ : Subgroup (Equiv.Perm (Fin 5))) ≃ Equiv.Perm (Fin 5) :=
    Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _
  rw [Fintype.sum_equiv e _ (fun σ => ((w (ctype5 σ) : ℝ) : ℂ) * ∏ i : Fin 5, B i (σ i))
    (fun σ => by simp [e, hχ])]
  exact sum_S5_class_corr hB hdiag w

/-! #### 3. Fundamental Building-Block Inequalities & All 7 `S_5` Immanant Theorems -/

lemma one_le_per5 {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    1 ≤ (permanent B).re := by
  have h4 := lieb_split_one_any hB 0
  have h4' : (permanent (B.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove)).re ≤ (permanent B).re := by
    simpa [hdiag 0] using h4
  have h1 := one_le_per4 (hB.submatrix (0 : Fin 5).succAbove) (fun i => hdiag _)
  linarith

lemma S4_sub_sums_eq {B : Matrix (Fin 5) (Fin 5) ℂ} (_hB : B.IsHermitian) (_hdiag : ∀ i, B i i = 1) :
    (∑ k : Fin 5, S2_4 (B.submatrix k.succAbove k.succAbove)) = 3 * T2_5 B ∧
    (∑ k : Fin 5, M2_4 (B.submatrix k.succAbove k.succAbove)) = T22_5 B ∧
    (∑ k : Fin 5, T3_4 (B.submatrix k.succAbove k.succAbove)) = 2 * T3_5 B ∧
    (∑ k : Fin 5, T4_4 (B.submatrix k.succAbove k.succAbove)) = T4_5 B := by
  have hsub : ∀ k : Fin 5, ∀ i j : Fin 4,
      yEntry (B.submatrix k.succAbove k.succAbove) i j = yEntry B (k.succAbove i) (k.succAbove j) := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [Fin.sum_univ_five]
    simp only [S2_4, hsub,
      show (0 : Fin 5).succAbove 0 = 1 from rfl, show (0 : Fin 5).succAbove 1 = 2 from rfl,
      show (0 : Fin 5).succAbove 2 = 3 from rfl, show (0 : Fin 5).succAbove 3 = 4 from rfl,
      show (1 : Fin 5).succAbove 0 = 0 from rfl, show (1 : Fin 5).succAbove 1 = 2 from rfl,
      show (1 : Fin 5).succAbove 2 = 3 from rfl, show (1 : Fin 5).succAbove 3 = 4 from rfl,
      show (2 : Fin 5).succAbove 0 = 0 from rfl, show (2 : Fin 5).succAbove 1 = 1 from rfl,
      show (2 : Fin 5).succAbove 2 = 3 from rfl, show (2 : Fin 5).succAbove 3 = 4 from rfl,
      show (3 : Fin 5).succAbove 0 = 0 from rfl, show (3 : Fin 5).succAbove 1 = 1 from rfl,
      show (3 : Fin 5).succAbove 2 = 2 from rfl, show (3 : Fin 5).succAbove 3 = 4 from rfl,
      show (4 : Fin 5).succAbove 0 = 0 from rfl, show (4 : Fin 5).succAbove 1 = 1 from rfl,
      show (4 : Fin 5).succAbove 2 = 2 from rfl, show (4 : Fin 5).succAbove 3 = 3 from rfl]
    unfold T2_5
    rw [sum_fin_ten]
    dsimp only [yOfB]; ring
  · rw [Fin.sum_univ_five]
    simp only [M2_4, hsub,
      show (0 : Fin 5).succAbove 0 = 1 from rfl, show (0 : Fin 5).succAbove 1 = 2 from rfl,
      show (0 : Fin 5).succAbove 2 = 3 from rfl, show (0 : Fin 5).succAbove 3 = 4 from rfl,
      show (1 : Fin 5).succAbove 0 = 0 from rfl, show (1 : Fin 5).succAbove 1 = 2 from rfl,
      show (1 : Fin 5).succAbove 2 = 3 from rfl, show (1 : Fin 5).succAbove 3 = 4 from rfl,
      show (2 : Fin 5).succAbove 0 = 0 from rfl, show (2 : Fin 5).succAbove 1 = 1 from rfl,
      show (2 : Fin 5).succAbove 2 = 3 from rfl, show (2 : Fin 5).succAbove 3 = 4 from rfl,
      show (3 : Fin 5).succAbove 0 = 0 from rfl, show (3 : Fin 5).succAbove 1 = 1 from rfl,
      show (3 : Fin 5).succAbove 2 = 2 from rfl, show (3 : Fin 5).succAbove 3 = 4 from rfl,
      show (4 : Fin 5).succAbove 0 = 0 from rfl, show (4 : Fin 5).succAbove 1 = 1 from rfl,
      show (4 : Fin 5).succAbove 2 = 2 from rfl, show (4 : Fin 5).succAbove 3 = 3 from rfl]
    unfold T22_5 Mdiag_5 Mout_5 Min_5 yOfB; ring
  · rw [Fin.sum_univ_five]
    simp only [T3_4, T3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 from rfl, show (0 : Fin 5).succAbove 1 = 2 from rfl,
      show (0 : Fin 5).succAbove 2 = 3 from rfl, show (0 : Fin 5).succAbove 3 = 4 from rfl,
      show (1 : Fin 5).succAbove 0 = 0 from rfl, show (1 : Fin 5).succAbove 1 = 2 from rfl,
      show (1 : Fin 5).succAbove 2 = 3 from rfl, show (1 : Fin 5).succAbove 3 = 4 from rfl,
      show (2 : Fin 5).succAbove 0 = 0 from rfl, show (2 : Fin 5).succAbove 1 = 1 from rfl,
      show (2 : Fin 5).succAbove 2 = 3 from rfl, show (2 : Fin 5).succAbove 3 = 4 from rfl,
      show (3 : Fin 5).succAbove 0 = 0 from rfl, show (3 : Fin 5).succAbove 1 = 1 from rfl,
      show (3 : Fin 5).succAbove 2 = 2 from rfl, show (3 : Fin 5).succAbove 3 = 4 from rfl,
      show (4 : Fin 5).succAbove 0 = 0 from rfl, show (4 : Fin 5).succAbove 1 = 1 from rfl,
      show (4 : Fin 5).succAbove 2 = 2 from rfl, show (4 : Fin 5).succAbove 3 = 3 from rfl]
    dsimp only [T3_5, T3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

lemma lieb_4_1_sum {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    5 + 3 * T2_5 B + T22_5 B + 2 * T3_5 B + T4_5 B ≤ 5 * (permanent B).re := by
  have hsum_le : ∑ k : Fin 5, (permanent (B.submatrix k.succAbove k.succAbove)).re ≤ 5 * (permanent B).re := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun k _ => by
      have hk := lieb_split_one_any hB k; simpa [hdiag k] using hk
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1
  have heq : ∑ k : Fin 5, (permanent (B.submatrix k.succAbove k.succAbove)).re =
      5 + 3 * T2_5 B + T22_5 B + 2 * T3_5 B + T4_5 B := by
    have hper4 : ∀ k : Fin 5, (permanent (B.submatrix k.succAbove k.succAbove)).re =
        1 + S2_4 (B.submatrix k.succAbove k.succAbove) + M2_4 (B.submatrix k.succAbove k.succAbove) +
        T3_4 (B.submatrix k.succAbove k.succAbove) + T4_4 (B.submatrix k.succAbove k.succAbove) := fun k =>
      permanent_fin4_corr (hB.submatrix k.succAbove).isHermitian (fun i => hdiag _)
    simp_rw [hper4, Finset.sum_add_distrib]
    have hs := S4_sub_sums_eq hB.isHermitian hdiag
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  linarith

lemma S4sum_det4_nonneg {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    0 ≤ 5 - 3 * T2_5 B + T22_5 B + 2 * T3_5 B - T4_5 B := by
  have hnn : 0 ≤ ∑ k : Fin 5, ((B.submatrix k.succAbove k.succAbove).det).re :=
    Finset.sum_nonneg fun k _ => (Complex.le_def.mp (hB.submatrix k.succAbove).det_nonneg).1
  have heq : ∑ k : Fin 5, ((B.submatrix k.succAbove k.succAbove).det).re =
      5 - 3 * T2_5 B + T22_5 B + 2 * T3_5 B - T4_5 B := by
    have hd4 : ∀ k : Fin 5, ((B.submatrix k.succAbove k.succAbove).det).re =
        1 - S2_4 (B.submatrix k.succAbove k.succAbove) + M2_4 (B.submatrix k.succAbove k.succAbove) +
        T3_4 (B.submatrix k.succAbove k.succAbove) - T4_4 (B.submatrix k.succAbove k.succAbove) := fun k =>
      det_fin4_corr (hB.submatrix k.succAbove).isHermitian (fun i => hdiag _)
    simp only [hd4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs := S4_sub_sums_eq hB.isHermitian hdiag
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
  linarith

lemma S4sum_d211_nonneg {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    0 ≤ 15 - 3 * T2_5 B - T22_5 B + T4_5 B := by
  have hnn : 0 ≤ ∑ k : Fin 5, (immanant ⊤ (repChar repS4_211) (B.submatrix k.succAbove k.succAbove)).re :=
    Finset.sum_nonneg fun k _ => (immanant_nonneg_of_rep ⊤ repS4_211 (hB.submatrix k.succAbove)).2
  have heq : ∑ k : Fin 5, (immanant ⊤ (repChar repS4_211) (B.submatrix k.succAbove k.succAbove)).re =
      15 - 3 * T2_5 B - T22_5 B + T4_5 B := by
    have hd : ∀ k : Fin 5, (immanant ⊤ (repChar repS4_211) (B.submatrix k.succAbove k.succAbove)).re =
        3 - S2_4 (B.submatrix k.succAbove k.succAbove) - M2_4 (B.submatrix k.succAbove k.succAbove) +
        T4_4 (B.submatrix k.succAbove k.succAbove) := fun k => by
      have hk := immanant_top_eq_sum_S4 ![3, -1, -1, 0, 1] (repChar repS4_211) repChar_S4_211
        (hB.submatrix k.succAbove).isHermitian (fun i => hdiag _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk; linarith
    simp only [hd, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs := S4_sub_sums_eq hB.isHermitian hdiag
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      hs.1, hs.2.1, hs.2.2.2]
    ring
  linarith

/-- Generic `(3, 2)` sum identity over the 10 splits of `Fin 5` into `{a, b, c} ⊔ {d, e}`. -/
private lemma sum_32_comb {B : Matrix (Fin 5) (Fin 5) ℂ} (_hB : B.IsHermitian) (_hdiag : ∀ i, B i i = 1)
    (a0 a2 a3 b0 b2 : ℝ) :
    let f (a b c d e : Fin 5) : ℝ :=
      (a0 + a2 * S3 (B.submatrix ![a, b, c] ![a, b, c]) + a3 * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
      (b0 + b2 * yEntry B d e)
    f 0 1 2 3 4 + f 0 1 3 2 4 + f 0 1 4 2 3 + f 0 2 3 1 4 + f 0 2 4 1 3 +
    f 0 3 4 1 2 + f 1 2 3 0 4 + f 1 2 4 0 3 + f 1 3 4 0 2 + f 2 3 4 0 1 =
      (10 * a0 * b0) + (3 * a2 * b0 + a0 * b2) * T2_5 B + (2 * a2 * b2) * T22_5 B +
      (a3 * b0) * T3_5 B + (a3 * b2) * T23_5 B := by
  dsimp only [S3, yEntry, T2_5, T22_5, Mdiag_5, Mout_5, Min_5, T3_5, T23_5, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sum_fin_ten]
  dsimp only [yOfB, yEntry]
  ring

/-- Single `(3, 2)` block inequality for any 5 distinct vertices `{a,b,c} ⊔ {d,e}` of `Fin 5`. -/
lemma block_32_corr {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1)
    (a b c d e : Fin 5) (hb : Function.Bijective ![d, e, a, b, c]) :
    (1 + S3 (B.submatrix ![a, b, c] ![a, b, c]) + T3 (B.submatrix ![a, b, c] ![a, b, c])) *
      (1 + yEntry B d e) ≤ (permanent B).re := by
  let g : Equiv.Perm (Fin 5) := Equiv.ofBijective ![d, e, a, b, c] hb
  have hlb := lieb_block_2_3 hB g
  have hp2 := permanent_fin2_herm ((hB.submatrix g).submatrix ![0, 1]).isHermitian
  have hp3 := permanent_fin3_corr ((hB.submatrix g).submatrix ![2, 3, 4]).isHermitian (fun i => hdiag _)
  have h2re : ((permanent ((B.submatrix g g).submatrix ![0, 1] ![0, 1]))).re = 1 + yEntry B d e := by
    simp only [hp2, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g,
      Equiv.ofBijective_apply, hdiag, one_mul, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    rfl
  have h2im : ((permanent ((B.submatrix g g).submatrix ![0, 1] ![0, 1]))).im = 0 := by
    simp only [hp2, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g,
      Equiv.ofBijective_apply, hdiag, one_mul, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero]
  have h3im : ((permanent ((B.submatrix g g).submatrix ![2, 3, 4] ![2, 3, 4]))).im = 0 :=
    (permanent_nonneg ((hB.submatrix g).submatrix ![2, 3, 4])).1
  have h3re : (permanent ((B.submatrix g g).submatrix ![2, 3, 4] ![2, 3, 4])).re =
      1 + S3 (B.submatrix ![a, b, c] ![a, b, c]) + T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
    have heq : (B.submatrix g g).submatrix ![2, 3, 4] ![2, 3, 4] = B.submatrix ![a, b, c] ![a, b, c] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [heq]; exact permanent_fin3_corr (hB.submatrix ![a, b, c]).isHermitian (fun i => hdiag _)
  rw [Complex.mul_re, h2re, h2im, h3re, h3im, zero_mul, sub_zero] at hlb
  linarith

lemma lieb_3_2_sum {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    10 + 4 * T2_5 B + 2 * T22_5 B + T3_5 B + T23_5 B ≤ 10 * (permanent B).re := by
  have b0 := block_32_corr hB hdiag 0 1 2 3 4 (by decide)
  have b1 := block_32_corr hB hdiag 0 1 3 2 4 (by decide)
  have b2 := block_32_corr hB hdiag 0 1 4 2 3 (by decide)
  have b3 := block_32_corr hB hdiag 0 2 3 1 4 (by decide)
  have b4 := block_32_corr hB hdiag 0 2 4 1 3 (by decide)
  have b5 := block_32_corr hB hdiag 0 3 4 1 2 (by decide)
  have b6 := block_32_corr hB hdiag 1 2 3 0 4 (by decide)
  have b7 := block_32_corr hB hdiag 1 2 4 0 3 (by decide)
  have b8 := block_32_corr hB hdiag 1 3 4 0 2 (by decide)
  have b9 := block_32_corr hB hdiag 2 3 4 0 1 (by decide)
  have hcomb := sum_32_comb hB.isHermitian hdiag 1 1 1 1 1
  linarith

lemma sum32_nonneg_blocks {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    0 ≤ 10 - 2 * T2_5 B - 2 * T22_5 B + T3_5 B + T23_5 B ∧       -- ∑ det3 * per2
    0 ≤ 10 - 4 * T2_5 B + 2 * T22_5 B + T3_5 B - T23_5 B ∧       -- ∑ det3 * det2
    0 ≤ 20 - 2 * T2_5 B - T3_5 B + T23_5 B ∧                      -- ∑ d_{[2,1]} * det2
    0 ≤ 3 * T2_5 B + 2 * T22_5 B + (3 / 2 : ℝ) * T3_5 B + (3 / 2 : ℝ) * T23_5 B ∧ -- ∑ (per3 - d_{[2,1]}/2) * per2
    0 ≤ T3_5 B + T2_5 B ∧                                         -- T3 + T2 ≥ 0
    0 ≤ T23_5 B + (1 / 4 : ℝ) * T2_5 B ∧                          -- T23 + T2/4 ≥ 0
    0 ≤ T23_5 B + (2 / 3 : ℝ) * T22_5 B ∧                         -- T23 + (2/3) T22 ≥ 0
    0 ≤ 3 * T2_5 B - 2 * T22_5 B := by                            -- 3 T2 - 2 T22 ≥ 0
  have htri : ∀ a b c : Fin 5,
      0 ≤ 1 - S3 (B.submatrix ![a, b, c] ![a, b, c]) + T3 (B.submatrix ![a, b, c] ![a, b, c]) ∧
      0 ≤ 2 - T3 (B.submatrix ![a, b, c] ![a, b, c]) ∧
      0 ≤ S3 (B.submatrix ![a, b, c] ![a, b, c]) + (3 / 2 : ℝ) * T3 (B.submatrix ![a, b, c] ![a, b, c]) ∧
      0 ≤ (1 / 3 : ℝ) * S3 (B.submatrix ![a, b, c] ![a, b, c]) + T3 (B.submatrix ![a, b, c] ![a, b, c]) ∧
      0 ≤ (1 / 4 : ℝ) + T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
    intro a b c
    have hSub := hB.submatrix ![a, b, c]
    have hd : ∀ i, (B.submatrix ![a, b, c] ![a, b, c]) i i = 1 := fun i => hdiag _
    have hsb := sharp_fin3_bounds hSub hd
    have hd21 : 0 ≤ 2 - T3 (B.submatrix ![a, b, c] ![a, b, c]) := by
      have h1 : ((B a b * B b c * B c a).re) ^ 2 ≤ yEntry B a b * yEntry B b c * yEntry B c a := by
        have hre : ((B a b * B b c * B c a).re) ^ 2 ≤ Complex.normSq (B a b * B b c * B c a) := by
          simp only [Complex.normSq_apply]; nlinarith [sq_nonneg (B a b * B b c * B c a).im]
        simpa only [map_mul, yEntry] using hre
      have hprod_le1 : yEntry B a b * yEntry B b c * yEntry B c a ≤ 1 := by
        have ha := yEntry_nonneg B a b; have hb := yEntry_nonneg B b c; have hc := yEntry_nonneg B c a
        have ha1 := yEntry_le_one hB hdiag a b; have hb1 := yEntry_le_one hB hdiag b c; have hc1 := yEntry_le_one hB hdiag c a
        have hbc1 : yEntry B b c * yEntry B c a ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hbc1 ha]
      simp only [T3, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    have hS3_nn : 0 ≤ S3 (B.submatrix ![a, b, c] ![a, b, c]) := by
      simp only [S3, yEntry, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith [Complex.normSq_nonneg (B a b), Complex.normSq_nonneg (B b c), Complex.normSq_nonneg (B a c)]
    refine ⟨by linarith [hsb.1], hd21, by linarith [hsb.2.2.1, hS3_nn], by linarith [hsb.2.2.1], by linarith [hsb.2.2.2.1]⟩
  have h1y : ∀ d e : Fin 5, 0 ≤ 1 + yEntry B d e ∧ 0 ≤ 1 - yEntry B d e ∧ 0 ≤ yEntry B d e := fun d e =>
    ⟨by linarith [yEntry_nonneg B d e], by linarith [yEntry_le_one hB hdiag d e], yEntry_nonneg B d e⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := sum_32_comb hB.isHermitian hdiag 1 (-1) 1 1 1
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ (1 + (-1) * S3 (B.submatrix ![a, b, c] ![a, b, c]) + 1 * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (1 + 1 * yEntry B d e) := fun a b c d e =>
      mul_nonneg (by linarith [(htri a b c).1]) (by linarith [(h1y d e).1])
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · have h := sum_32_comb hB.isHermitian hdiag 1 (-1) 1 1 (-1)
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ (1 + (-1) * S3 (B.submatrix ![a, b, c] ![a, b, c]) + 1 * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (1 + (-1) * yEntry B d e) := fun a b c d e =>
      mul_nonneg (by linarith [(htri a b c).1]) (by linarith [(h1y d e).2.1])
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · have h := sum_32_comb hB.isHermitian hdiag 2 0 (-1) 1 (-1)
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ (2 + 0 * S3 (B.submatrix ![a, b, c] ![a, b, c]) + (-1) * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (1 + (-1) * yEntry B d e) := fun a b c d e =>
      mul_nonneg (by linarith [(htri a b c).2.1]) (by linarith [(h1y d e).2.1])
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · have h := sum_32_comb hB.isHermitian hdiag 0 1 (3 / 2) 1 1
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ (0 + 1 * S3 (B.submatrix ![a, b, c] ![a, b, c]) + (3 / 2 : ℝ) * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (1 + 1 * yEntry B d e) := fun a b c d e =>
      mul_nonneg (by linarith [(htri a b c).2.2.1]) (by linarith [(h1y d e).1])
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · have h := sum_32_comb hB.isHermitian hdiag 0 (1 / 3) 1 1 0
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ (0 + (1 / 3 : ℝ) * S3 (B.submatrix ![a, b, c] ![a, b, c]) + 1 * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (1 + 0 * yEntry B d e) := fun a b c d e => by linarith [(htri a b c).2.2.2.1]
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · have h := sum_32_comb hB.isHermitian hdiag (1 / 4) 0 1 0 1
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ ((1 / 4 : ℝ) + 0 * S3 (B.submatrix ![a, b, c] ![a, b, c]) + 1 * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (0 + 1 * yEntry B d e) := fun a b c d e =>
      mul_nonneg (by linarith [(htri a b c).2.2.2.2]) (by linarith [(h1y d e).2.2])
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · have h := sum_32_comb hB.isHermitian hdiag 0 (1 / 3) 1 0 1
    have hnn : ∀ a b c d e : Fin 5,
        0 ≤ (0 + (1 / 3 : ℝ) * S3 (B.submatrix ![a, b, c] ![a, b, c]) + 1 * T3 (B.submatrix ![a, b, c] ![a, b, c])) *
            (0 + 1 * yEntry B d e) := fun a b c d e =>
      mul_nonneg (by linarith [(htri a b c).2.2.2.1]) (by linarith [(h1y d e).2.2])
    linarith [hnn 0 1 2 3 4, hnn 0 1 3 2 4, hnn 0 1 4 2 3, hnn 0 2 3 1 4, hnn 0 2 4 1 3,
              hnn 0 3 4 1 2, hnn 1 2 3 0 4, hnn 1 2 4 0 3, hnn 1 3 4 0 2, hnn 2 3 4 0 1]
  · -- `3 * T2_5 B - 2 * T22_5 B ≥ 0` since `2 * y_i * y_j ≤ y_i + y_j` for `y_i, y_j ∈ [0, 1]`!
    have hy01 : ∀ i : Fin 10, 0 ≤ yOfB B i ∧ yOfB B i ≤ 1 := fun i => by
      fin_cases i <;> exact ⟨yEntry_nonneg B _ _, yEntry_le_one hB hdiag _ _⟩
    have h2 : ∀ i j : Fin 10, 2 * (yOfB B i * yOfB B j) ≤ yOfB B i + yOfB B j := fun i j => by
      have hi := hy01 i; have hj := hy01 j; nlinarith
    have hT2 : T2_5 B = yOfB B 0 + yOfB B 1 + yOfB B 2 + yOfB B 3 + yOfB B 4 +
        yOfB B 5 + yOfB B 6 + yOfB B 7 + yOfB B 8 + yOfB B 9 := by
      unfold T2_5; exact sum_fin_ten (yOfB B)
    dsimp only [T22_5, Mdiag_5, Mout_5, Min_5]
    linarith [h2 0 5, h2 1 6, h2 2 7, h2 3 8, h2 4 9,
              h2 0 2, h2 1 3, h2 2 4, h2 3 0, h2 4 1,
              h2 5 6, h2 6 7, h2 7 8, h2 8 9, h2 9 5]

/-- Exact 5-cycle matching bounds `|T5_a B| ≤ (4/5) T22_5 B` and `|T5_b B| ≤ (4/5) T22_5 B`! -/
lemma abs_T5a_T5b_le {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    |T5_a B| ≤ (4 / 5 : ℝ) * T22_5 B ∧ |T5_b B| ≤ (4 / 5 : ℝ) * T22_5 B := by
  have hcyc : ∀ a b c d e : Fin 5,
      |2 * (B a b * B b c * B c d * B d e * B e a).re| ≤
        (2 / 5 : ℝ) * (yEntry B a b * yEntry B c d + yEntry B b c * yEntry B d e +
          yEntry B c d * yEntry B e a + yEntry B d e * yEntry B a b + yEntry B e a * yEntry B b c) := by
    intro a b c d e
    have hre : |2 * (B a b * B b c * B c d * B d e * B e a).re| ≤
        2 * Real.sqrt (yEntry B a b * yEntry B b c * yEntry B c d * yEntry B d e * yEntry B e a) := by
      have h1 : |(B a b * B b c * B c d * B d e * B e a).re| ≤ ‖B a b * B b c * B c d * B d e * B e a‖ :=
        Complex.abs_re_le_norm _
      have hsq : ‖B a b * B b c * B c d * B d e * B e a‖ =
          Real.sqrt (yEntry B a b * yEntry B b c * yEntry B c d * yEntry B d e * yEntry B e a) := by
        have hnsq : Complex.normSq (B a b * B b c * B c d * B d e * B e a) =
            yEntry B a b * yEntry B b c * yEntry B c d * yEntry B d e * yEntry B e a := by
          simp only [map_mul]; rfl
        rw [← hnsq, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← hsq]
      linarith
    have hcm := CertF20.cycle5_matching_bound
      (yEntry_nonneg B a b) (yEntry_nonneg B b c) (yEntry_nonneg B c d) (yEntry_nonneg B d e) (yEntry_nonneg B e a)
      (yEntry_le_one hB hdiag a b) (yEntry_le_one hB hdiag b c) (yEntry_le_one hB hdiag c d)
      (yEntry_le_one hB hdiag d e) (yEntry_le_one hB hdiag e a)
    linarith
  have hsym : ∀ i j : Fin 5, yEntry B i j = yEntry B j i := fun i j => yEntry_symm hB.isHermitian i j
  have habs6 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      |2 * (x1 + x2 + x3 + x4 + x5 + x6)| ≤
        |2 * x1| + |2 * x2| + |2 * x3| + |2 * x4| + |2 * x5| + |2 * x6| := by
    intro x1 x2 x3 x4 x5 x6
    have heq : 2 * (x1 + x2 + x3 + x4 + x5 + x6) =
        2 * x1 + 2 * x2 + 2 * x3 + 2 * x4 + 2 * x5 + 2 * x6 := by ring
    rw [heq]
    have h1 := abs_add_le (2 * x1 + 2 * x2 + 2 * x3 + 2 * x4 + 2 * x5) (2 * x6)
    have h2 := abs_add_le (2 * x1 + 2 * x2 + 2 * x3 + 2 * x4) (2 * x5)
    have h3 := abs_add_le (2 * x1 + 2 * x2 + 2 * x3) (2 * x4)
    have h4 := abs_add_le (2 * x1 + 2 * x2) (2 * x3)
    have h5 := abs_add_le (2 * x1) (2 * x2)
    linarith
  constructor
  · have c1 := hcyc 0 1 2 3 4; have c2 := hcyc 0 1 3 4 2; have c3 := hcyc 0 1 4 2 3
    have c4 := hcyc 0 2 1 4 3; have c5 := hcyc 0 2 3 1 4; have c6 := hcyc 0 3 1 2 4
    simp only [hsym 4 0, hsym 2 0, hsym 3 0, hsym 4 2, hsym 2 1, hsym 4 3, hsym 3 1] at c1 c2 c3 c4 c5 c6
    have habs := habs6
      (B 0 1 * B 1 2 * B 2 3 * B 3 4 * B 4 0).re (B 0 1 * B 1 3 * B 3 4 * B 4 2 * B 2 0).re
      (B 0 1 * B 1 4 * B 4 2 * B 2 3 * B 3 0).re (B 0 2 * B 2 1 * B 1 4 * B 4 3 * B 3 0).re
      (B 0 2 * B 2 3 * B 3 1 * B 1 4 * B 4 0).re (B 0 3 * B 3 1 * B 1 2 * B 2 4 * B 4 0).re
    dsimp only [T5_a, T22_5, Mdiag_5, Mout_5, Min_5, yOfB]
    linarith
  · have c1 := hcyc 0 1 2 4 3; have c2 := hcyc 0 1 3 2 4; have c3 := hcyc 0 1 4 3 2
    have c4 := hcyc 0 2 1 3 4; have c5 := hcyc 0 2 4 1 3; have c6 := hcyc 0 3 2 1 4
    simp only [hsym 3 0, hsym 4 0, hsym 2 0, hsym 4 3, hsym 3 2, hsym 2 1, hsym 4 1] at c1 c2 c3 c4 c5 c6
    have habs := habs6
      (B 0 1 * B 1 2 * B 2 4 * B 4 3 * B 3 0).re (B 0 1 * B 1 3 * B 3 2 * B 2 4 * B 4 0).re
      (B 0 1 * B 1 4 * B 4 3 * B 3 2 * B 2 0).re (B 0 2 * B 2 1 * B 1 3 * B 3 4 * B 4 0).re
      (B 0 2 * B 2 4 * B 4 1 * B 1 3 * B 3 0).re (B 0 3 * B 3 2 * B 2 1 * B 1 4 * B 4 0).re
    dsimp only [T5_b, T22_5, Mdiag_5, Mout_5, Min_5, yOfB]
    linarith

/-- Exact `(2, 3)` crossing proof of `(S_5, [3, 2])`:
`3 * (5 * permanent A - d_{[3,2]}(A)) = ∑_{g ∈ G10} (2 * c1_23 (A[g]) + c2_23 (A[g])) ≥ 0`! -/
theorem S5_32_le_per5 {A : Matrix (Fin 5) (Fin 5) ℂ} (hA : A.PosSemidef) :
    (immanant ⊤ (repChar repS5_32) A).re ≤ 5 * (permanent A).re := by
  let G10 : List (Equiv.Perm (Fin 5)) :=
    [mkP5 0 1 2 3 4, mkP5 0 2 1 3 4, mkP5 0 3 1 2 4, mkP5 0 4 1 2 3, mkP5 1 2 0 3 4,
     mkP5 1 3 0 2 4, mkP5 1 4 0 2 3, mkP5 2 3 0 1 4, mkP5 2 4 0 1 3, mkP5 3 4 0 1 2]
  have hcount : ∀ τ : Equiv.Perm (Fin 5),
      2 * (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S1_23)) : ℤ) +
      (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S2_23)) : ℤ) =
        3 * (5 - (mat32Z τ).trace) := by
    intro τ; rw [tr_mat32Z τ]
    have hS1_eq : (fun g : Equiv.Perm (Fin 5) => decide (g⁻¹ * τ * g ∈ S1_23)) =
        (fun g : Equiv.Perm (Fin 5) =>
          let s := g⁻¹ * τ * g
          decide ((s 0 < 2 ∧ 2 ≤ s 1) ∨ (2 ≤ s 0 ∧ s 1 < 2))) := by
      funext g; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, decide_eq_true_iff]; simp [S1_23]
    have hS2_eq : (fun g : Equiv.Perm (Fin 5) => decide (g⁻¹ * τ * g ∈ S2_23)) =
        (fun g : Equiv.Perm (Fin 5) =>
          let s := g⁻¹ * τ * g
          decide (2 ≤ s 0 ∧ 2 ≤ s 1)) := by
      funext g; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, decide_eq_true_iff]; simp [S2_23]
    rw [hS1_eq, hS2_eq]
    have hfast : ∀ x : Equiv.Perm (Fin 5),
        2 * (G10.countP (fun g => let s := g⁻¹ * x * g; decide ((s 0 < 2 ∧ 2 ≤ s 1) ∨ (2 ≤ s 0 ∧ s 1 < 2))) : ℤ) +
        (G10.countP (fun g => let s := g⁻¹ * x * g; decide (2 ≤ s 0 ∧ 2 ≤ s 1)) : ℤ) =
          3 * (5 - ![(5 : ℤ), 1, 1, -1, 1, -1, 0] (ctype5 x)) := by decide
    exact hfast τ
  have hsum_nn : 0 ≤ (G10.map (fun g : Equiv.Perm (Fin 5) =>
      2 * (c1_23_complex (A.submatrix (⇑g) (⇑g))).re + (c2_23_complex (A.submatrix (⇑g) (⇑g))).re)).sum := by
    apply List.sum_nonneg
    intro r hr; simp only [List.mem_map] at hr; rcases hr with ⟨g, _, rfl⟩
    obtain ⟨_, _, hc1, _, hc2⟩ := lieb_crossing_2_3 (hA.submatrix (⇑g))
    linarith
  have hconj_c1 : ∀ g : Equiv.Perm (Fin 5),
      c1_23_complex (A.submatrix (⇑g) (⇑g)) =
        ∑ τ : Equiv.Perm (Fin 5), if g⁻¹ * τ * g ∈ S1_23 then ∏ i : Fin 5, A i (τ i) else 0 := by
    intro g; unfold c1_23_complex
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun σ => g * σ * g⁻¹)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mul_assoc] using hσ⟩)
      (fun a _ b _ h => by
        dsimp only at h
        have h1 : g⁻¹ * (g * a * g⁻¹) * g = g⁻¹ * (g * b * g⁻¹) * g := by rw [h]
        simpa [mul_assoc] using h1)
      (fun τ hτ => ⟨g⁻¹ * τ * g, (Finset.mem_filter.mp hτ).2, by simp [mul_assoc]⟩)
      (fun σ _ =>
        Fintype.prod_equiv g (fun i => A (g i) (g (σ i))) (fun j => A j ((g * σ * g⁻¹) j))
          (fun i => by simp [Equiv.Perm.mul_apply]))
  have hconj_c2 : ∀ g : Equiv.Perm (Fin 5),
      c2_23_complex (A.submatrix (⇑g) (⇑g)) =
        ∑ τ : Equiv.Perm (Fin 5), if g⁻¹ * τ * g ∈ S2_23 then ∏ i : Fin 5, A i (τ i) else 0 := by
    intro g; unfold c2_23_complex
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun σ => g * σ * g⁻¹)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mul_assoc] using hσ⟩)
      (fun a _ b _ h => by
        dsimp only at h
        have h1 : g⁻¹ * (g * a * g⁻¹) * g = g⁻¹ * (g * b * g⁻¹) * g := by rw [h]
        simpa [mul_assoc] using h1)
      (fun τ hτ => ⟨g⁻¹ * τ * g, (Finset.mem_filter.mp hτ).2, by simp [mul_assoc]⟩)
      (fun σ _ =>
        Fintype.prod_equiv g (fun i => A (g i) (g (σ i))) (fun j => A j ((g * σ * g⁻¹) j))
          (fun i => by simp [Equiv.Perm.mul_apply]))
  have hsum_eq : (G10.map (fun g : Equiv.Perm (Fin 5) =>
      2 * (c1_23_complex (A.submatrix (⇑g) (⇑g))).re + (c2_23_complex (A.submatrix (⇑g) (⇑g))).re)).sum =
      3 * (5 * (permanent A).re - (immanant ⊤ (repChar repS5_32) A).re) := by
    have hlist_sum : ∀ (L : List (Equiv.Perm (Fin 5))) (f : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5) → ℝ),
        (L.map (fun g => ∑ τ : Equiv.Perm (Fin 5), f g τ)).sum =
          ∑ τ : Equiv.Perm (Fin 5), (L.map (fun g => f g τ)).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons g gs ih => simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    have hcountP : ∀ (L : List (Equiv.Perm (Fin 5))) (p : Equiv.Perm (Fin 5) → Bool) (r : ℝ),
        (L.map (fun g => if p g = true then r else 0)).sum = ((L.countP p : ℕ) : ℝ) * r := by
      intro L p r
      induction L with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        cases p g
        · simp
        · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    have h1 : (G10.map (fun g : Equiv.Perm (Fin 5) =>
        2 * (c1_23_complex (A.submatrix (⇑g) (⇑g))).re + (c2_23_complex (A.submatrix (⇑g) (⇑g))).re)).sum =
        (G10.map (fun g : Equiv.Perm (Fin 5) => ∑ τ : Equiv.Perm (Fin 5),
          (2 * (if decide (g⁻¹ * τ * g ∈ S1_23) = true then (∏ i : Fin 5, A i (τ i)).re else 0) +
           (if decide (g⁻¹ * τ * g ∈ S2_23) = true then (∏ i : Fin 5, A i (τ i)).re else 0)))).sum := by
      congr 1; apply List.map_congr_left; intro g _
      rw [hconj_c1 g, hconj_c2 g, Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro τ _
      split_ifs <;> simp_all
    rw [h1, hlist_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin 5),
        (G10.map (fun g =>
          2 * (if decide (g⁻¹ * τ * g ∈ S1_23) = true then (∏ i : Fin 5, A i (τ i)).re else 0) +
          (if decide (g⁻¹ * τ * g ∈ S2_23) = true then (∏ i : Fin 5, A i (τ i)).re else 0))).sum =
        3 * (5 - ((mat32Z τ).trace : ℝ)) * (∏ i : Fin 5, A i (τ i)).re := by
      intro τ
      have hsp : ∀ (L : List (Equiv.Perm (Fin 5))) (f1 f2 : Equiv.Perm (Fin 5) → ℝ),
          (L.map (fun g => 2 * f1 g + f2 g)).sum = 2 * (L.map f1).sum + (L.map f2).sum := by
        intro L f1 f2; induction L with | nil => simp | cons x xs ih => simp [ih]; ring
      rw [hsp, hcountP, hcountP]
      have hcR : (2 * (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S1_23)) : ℝ) +
          (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S2_23)) : ℝ)) = 3 * (5 - ((mat32Z τ).trace : ℝ)) := by
        exact_mod_cast hcount τ
      calc 2 * ((G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S1_23)) : ℝ) * (∏ i : Fin 5, A i (τ i)).re) +
            (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S2_23)) : ℝ) * (∏ i : Fin 5, A i (τ i)).re
          = (2 * (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S1_23)) : ℝ) +
              (G10.countP (fun g => decide (g⁻¹ * τ * g ∈ S2_23)) : ℝ)) * (∏ i : Fin 5, A i (τ i)).re := by ring
        _ = 3 * (5 - ((mat32Z τ).trace : ℝ)) * (∏ i : Fin 5, A i (τ i)).re := by rw [hcR]
    simp_rw [hterm]
    unfold permanent immanant
    let e : (⊤ : Subgroup (Equiv.Perm (Fin 5))) ≃ Equiv.Perm (Fin 5) :=
      Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _
    rw [Fintype.sum_equiv e _ (fun τ => (((mat32Z τ).trace : ℤ) : ℂ) * ∏ i : Fin 5, A i (τ i))
      (fun σ => by simp [e, repChar, repS5_32, Matrix.trace])]
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro τ _
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]; ring
  linarith

/-- ALL 7 irreducible `S_5` immanant bounds on ANY `5 × 5` correlation matrix `B`! -/
theorem S5_seven_immanants_le_per5 {B : Matrix (Fin 5) (Fin 5) ℂ}
    (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant ⊤ (repChar repS5_5) B).re ≤ 1 * (permanent B).re ∧
    (immanant ⊤ (repChar repS5_11111) B).re ≤ 1 * (permanent B).re ∧
    (immanant ⊤ (repChar repS5_41) B).re ≤ 4 * (permanent B).re ∧
    (immanant ⊤ (repChar repS5_2111) B).re ≤ 4 * (permanent B).re ∧
    (immanant ⊤ (repChar repS5_311) B).re ≤ 6 * (permanent B).re ∧
    (immanant ⊤ (repChar repS5_32) B).re ≤ 5 * (permanent B).re ∧
    (immanant ⊤ (repChar repS5_221) B).re ≤ 5 * (permanent B).re := by
  have hper := permanent_fin5_corr hB.isHermitian hdiag
  have hdet := det_fin5_corr hB.isHermitian hdiag
  have h1per := one_le_per5 hB hdiag
  have hL41 := lieb_4_1_sum hB hdiag
  have hbl := sum32_nonneg_blocks hB hdiag
  -- 1. `[5]`
  have h_5 : (immanant ⊤ (repChar repS5_5) B).re ≤ 1 * (permanent B).re := by
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_5]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  -- 2. `[1^5]` (`det_5 ≤ 1 ≤ per_5` by Hadamard)
  have h_11111 : (immanant ⊤ (repChar repS5_11111) B).re ≤ 1 * (permanent B).re := by
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_11111]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hhad := hadamard_corr hB hdiag
    linarith
  -- 3. `[4, 1]` (`4 per_5 - d_{[4,1]} = 5 per_5 - ∑ per_4 ≥ 0`!)
  have h_41 : (immanant ⊤ (repChar repS5_41) B).re ≤ 4 * (permanent B).re := by
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_41]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  -- 4. `[2, 1^3]` (`d_{[2,1^3]} = ∑ det_4 - det_5 ≤ 4 ≤ 4 per_5` by Spectral Hook Theorem!)
  have h_2111 : (immanant ⊤ (repChar repS5_2111) B).re ≤ 4 * (permanent B).re := by
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_2111]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hhook := sum_det4_sub_det5_le_four hB hdiag
    have hsum_det4 : (∑ k : Fin 5, (B.submatrix k.succAbove k.succAbove).det).re =
        5 - 3 * T2_5 B + T22_5 B + 2 * T3_5 B - T4_5 B := by
      rw [Complex.re_sum]
      have hd4 : ∀ k : Fin 5, ((B.submatrix k.succAbove k.succAbove).det).re =
          1 - S2_4 (B.submatrix k.succAbove k.succAbove) + M2_4 (B.submatrix k.succAbove k.succAbove) +
          T3_4 (B.submatrix k.succAbove k.succAbove) - T4_4 (B.submatrix k.succAbove k.succAbove) := fun k =>
        det_fin4_corr (hB.submatrix k.succAbove).isHermitian (fun i => hdiag _)
      simp only [hd4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs := S4_sub_sums_eq hB.isHermitian hdiag
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
        hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]
    linarith
  -- 5. `[3, 1, 1]` (`d_{[3,1,1]} = 6 - 2 T22_5 + T5_5 ≤ 6 - (2/5) T22_5 ≤ 6 ≤ 6 per_5`!)
  have h_311 : (immanant ⊤ (repChar repS5_311) B).re ≤ 6 * (permanent B).re := by
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_311]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h5ab := abs_T5a_T5b_le hB hdiag
    have ha := (abs_le.mp h5ab.1).2
    have hb := (abs_le.mp h5ab.2).2
    have hT22_nn : 0 ≤ T22_5 B := by
      dsimp only [T22_5, Mdiag_5, Mout_5, Min_5, yOfB]
      repeat first | exact yEntry_nonneg B _ _ | apply add_nonneg | apply mul_nonneg
    dsimp only [T5_5]; linarith
  -- 6. `[3, 2]` (exact `(2, 3)` crossing decomposition!)
  have h_32 : (immanant ⊤ (repChar repS5_32) B).re ≤ 5 * (permanent B).re := S5_32_le_per5 hB
  -- 7. `[2, 2, 1]` (exact 5-term rational identity!)
  have h_221 : (immanant ⊤ (repChar repS5_221) B).re ≤ 5 * (permanent B).re := by
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_221]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hbl.2.2.2.1, hbl.2.2.2.2.1, hbl.2.2.2.2.2.1, hbl.2.2.2.2.2.2.2]
  exact ⟨h_5, h_11111, h_41, h_2111, h_311, h_32, h_221⟩

/-- Complete character-completeness theorem for `S_5`: EVERY irreducible representation `ρ` of `S_5`
satisfies `(immanant ⊤ (repChar ρ) B).re ≤ d * (permanent B).re`! -/
theorem S5_irred_corr
    {d : ℕ} (ρ : (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant ⊤ (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  let degs : Fin 7 → ℕ := ![1, 1, 4, 4, 6, 5, 5]
  let reps : ∀ i : Fin 7, (⊤ : Subgroup (Equiv.Perm (Fin 5))) →* Matrix (Fin (degs i)) (Fin (degs i)) ℂ :=
    fun i => match i with
      | 0 => repS5_5 | 1 => repS5_11111 | 2 => repS5_41 | 3 => repS5_2111
      | 4 => repS5_311 | 5 => repS5_32 | 6 => repS5_221
  have hparseval : ∀ f : (⊤ : Subgroup (Equiv.Perm (Fin 5))) → ℂ, (∀ g h, f (g * h * g⁻¹) = f h) →
      ∑ i : Fin 7, Complex.normSq (charInner f (repChar (reps i))) =
        (Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 5))) : ℝ)⁻¹ * ∑ g, Complex.normSq (f g) := by
    intro f hcf
    let repElem : Fin 7 → Equiv.Perm (Fin 5) := repS5Elem
    have hconj : ∀ σ : Equiv.Perm (Fin 5), ∃ g : Equiv.Perm (Fin 5), g * repElem (ctype5 σ) * g⁻¹ = σ :=
      S5_conj_repElem
    have hf_const : ∀ σ : (⊤ : Subgroup (Equiv.Perm (Fin 5))), f σ = f ⟨repElem (ctype5 σ.1), Subgroup.mem_top _⟩ := by
      intro σ; obtain ⟨g, hg⟩ := hconj σ.1
      have h1 := hcf ⟨g, Subgroup.mem_top _⟩ ⟨repElem (ctype5 σ.1), Subgroup.mem_top _⟩
      have hEq : (⟨g, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Equiv.Perm (Fin 5)))) *
          ⟨repElem (ctype5 σ.1), Subgroup.mem_top _⟩ * (⟨g, Subgroup.mem_top _⟩)⁻¹ = σ := Subtype.ext hg
      rw [hEq] at h1; exact h1
    let z : Fin 7 → ℂ := fun c => f ⟨repElem c, Subgroup.mem_top _⟩
    have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 5))) = 120 := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _),
        Fintype.card_perm, Fintype.card_fin]; decide
    have hct_match : ∀ c : Fin 8,
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 0 ↔ c = 0) ∧
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 1 ↔ c = 1) ∧
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 2 ↔ c = 2) ∧
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 3 ↔ c = 3) ∧
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 4 ↔ c = 4) ∧
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 5 ↔ c = 5) ∧
        ((match c with | 0 => (0 : Fin 7) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 6) = 6 ↔ c = 6 ∨ c = 7) := by
      decide
    have hct_eq_lt6 : ∀ (a : Fin 7) (b : Fin 8),
        ((a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
         (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 4) ∨ (a = 5 ∧ b = 5)) →
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = a) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = b) := by
      intro a b hab; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold ctype5
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hct_match (ctype5A5 σ)).1
      · exact (hct_match (ctype5A5 σ)).2.1
      · exact (hct_match (ctype5A5 σ)).2.2.1
      · exact (hct_match (ctype5A5 σ)).2.2.2.1
      · exact (hct_match (ctype5A5 σ)).2.2.2.2.1
      · exact (hct_match (ctype5A5 σ)).2.2.2.2.2.1
    have hct_eq_6 : Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 6) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = 6) ∪
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = 7) := by
      ext σ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; unfold ctype5
      exact (hct_match (ctype5A5 σ)).2.2.2.2.2.2
    have hfib_card :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 0)).card = 1 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 1)).card = 10 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 2)).card = 15 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 3)).card = 20 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 4)).card = 20 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 5)).card = 30 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5 σ = 6)).card = 24 := by
      have hf := S5_class_filter_eq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hct_eq_lt6 0 0 (by simp), hf.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hct_eq_lt6 1 1 (by simp), hf.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hct_eq_lt6 2 2 (by simp), hf.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hct_eq_lt6 3 3 (by simp), hf.2.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hct_eq_lt6 4 4 (by simp), hf.2.2.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hct_eq_lt6 5 5 (by simp), hf.2.2.2.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · have hdisj : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = 6))
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = 7)) := by
          rw [Finset.disjoint_left]; intro σ h6 h7
          have := (Finset.mem_filter.mp h6).2.symm.trans (Finset.mem_filter.mp h7).2; exact absurd this (by decide)
        rw [hct_eq_6, Finset.card_union_of_disjoint hdisj, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
          List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
    have hsum_top : ∀ F : (⊤ : Subgroup (Equiv.Perm (Fin 5))) → ℂ,
        (∀ σ, F σ = F ⟨repElem (ctype5 σ.1), Subgroup.mem_top _⟩) →
        ∑ σ : (⊤ : Subgroup (Equiv.Perm (Fin 5))), F σ =
          F ⟨repElem 0, Subgroup.mem_top _⟩ + 10 * F ⟨repElem 1, Subgroup.mem_top _⟩ +
          15 * F ⟨repElem 2, Subgroup.mem_top _⟩ + 20 * F ⟨repElem 3, Subgroup.mem_top _⟩ +
          20 * F ⟨repElem 4, Subgroup.mem_top _⟩ + 30 * F ⟨repElem 5, Subgroup.mem_top _⟩ +
          24 * F ⟨repElem 6, Subgroup.mem_top _⟩ := by
      intro F hF
      let e : (⊤ : Subgroup (Equiv.Perm (Fin 5))) ≃ Equiv.Perm (Fin 5) :=
        Equiv.subtypeUnivEquiv fun _ => Subgroup.mem_top _
      rw [Fintype.sum_equiv e F (fun σ => F ⟨repElem (ctype5 σ), Subgroup.mem_top _⟩) (fun σ => hF σ)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := ctype5) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hconst : ∀ k : Fin 7,
          ∑ σ ∈ Finset.univ.filter (fun σ => ctype5 σ = k), F ⟨repElem (ctype5 σ), Subgroup.mem_top _⟩ =
            ((Finset.univ.filter (fun σ => ctype5 σ = k)).card : ℂ) * F ⟨repElem k, Subgroup.mem_top _⟩ := by
        intro k
        rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, nsmul_eq_mul]
      simp_rw [hconst, Fin.sum_univ_seven, hfib_card.1, hfib_card.2.1, hfib_card.2.2.1, hfib_card.2.2.2.1,
        hfib_card.2.2.2.2.1, hfib_card.2.2.2.2.2.1, hfib_card.2.2.2.2.2.2]
      push_cast; ring
    have hsum_topR : ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 5))), Complex.normSq (f g) =
        Complex.normSq (z 0) + 10 * Complex.normSq (z 1) + 15 * Complex.normSq (z 2) +
        20 * Complex.normSq (z 3) + 20 * Complex.normSq (z 4) + 30 * Complex.normSq (z 5) +
        24 * Complex.normSq (z 6) := by
      have hC := hsum_top (fun g => ((Complex.normSq (f g) : ℝ) : ℂ)) (fun σ => by rw [hf_const σ])
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hre
    have hct_rep : ∀ c : Fin 7, ctype5 (repElem c) = c := by decide
    have hinner : ∀ (i : Fin 7) (w : Fin 7 → ℝ),
        (∀ σ, repChar (reps i) σ = ((w (ctype5 σ.1) : ℝ) : ℂ)) →
        charInner f (repChar (reps i)) =
          (((120 : ℝ)⁻¹ : ℝ) : ℂ) * (w 0 * z 0 + 10 * w 1 * z 1 + 15 * w 2 * z 2 + 20 * w 3 * z 3 +
                         20 * w 4 * z 4 + 30 * w 5 * z 5 + 24 * w 6 * z 6) := by
      intro i w hw; unfold charInner; rw [hcard]
      have hinv120 : ((120 : ℕ) : ℂ)⁻¹ = (((120 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv120]; congr 1
      rw [hsum_top (fun σ => f σ * starRingEnd ℂ (repChar (reps i) σ)) (fun σ => by
        rw [hf_const σ, hw σ, hw ⟨repElem (ctype5 σ.1), Subgroup.mem_top _⟩, hct_rep])]
      simp only [hw, hct_rep, Complex.conj_ofReal]; dsimp [z]; ring
    have hi0 := hinner 0 ![1, 1, 1, 1, 1, 1, 1] repChar_S5_5
    have hi1 := hinner 1 ![1, -1, 1, 1, -1, -1, 1] repChar_S5_11111
    have hi2 := hinner 2 ![4, 2, 0, 1, -1, 0, -1] repChar_S5_41
    have hi3 := hinner 3 ![4, -2, 0, 1, 1, 0, -1] repChar_S5_2111
    have hi4 := hinner 4 ![6, 0, -2, 0, 0, 0, 1] repChar_S5_311
    have hi5 := hinner 5 ![5, 1, 1, -1, 1, -1, 0] repChar_S5_32
    have hi6 := hinner 6 ![5, -1, 1, -1, -1, 1, 0] repChar_S5_221
    rw [Fin.sum_univ_seven, hi0, hi1, hi2, hi3, hi4, hi5, hi6, hcard, hsum_topR]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    norm_num
    ring
  obtain ⟨i, hi⟩ := irredChar_mem_of_parseval degs reps hparseval ρ hρ
  have hd_eq : d = degs i := by
    have h1 := congrFun hi 1; rw [repChar_one, repChar_one] at h1; exact_mod_cast h1
  rw [hi, hd_eq]
  have hsev := S5_seven_immanants_le_per5 hB hdiag
  fin_cases i
  · change _ ≤ ((1 : ℕ) : ℝ) * _; rw [Nat.cast_one]; exact hsev.1
  · change _ ≤ ((1 : ℕ) : ℝ) * _; rw [Nat.cast_one]; exact hsev.2.1
  · exact hsev.2.2.1
  · exact hsev.2.2.2.1
  · exact hsev.2.2.2.2.1
  · exact hsev.2.2.2.2.2.1
  · exact hsev.2.2.2.2.2.2

/-! #### 4. Alternating Group `A_5` (All 5 Irreps via `6 × 3` Intertwiner over `ℤ[√5]` + `P1`) -/

def A5Subgroup : Subgroup (Equiv.Perm (Fin 5)) := Equiv.Perm.sign.ker

private lemma A5_class_iff (σ : Equiv.Perm (Fin 5)) :
    σ ∈ A5Subgroup ↔ ctype5A5 σ = 0 ∨ ctype5A5 σ = 2 ∨ ctype5A5 σ = 3 ∨ ctype5A5 σ = 6 ∨ ctype5A5 σ = 7 := by
  change Equiv.Perm.sign σ = 1 ↔ _
  have hZ : Equiv.Perm.sign σ = 1 ↔ (Equiv.Perm.sign σ : ℤ) = 1 :=
    ⟨fun h => by simp [h], fun h => Units.ext h⟩
  rw [hZ, sgn_ctype5 σ, ctype5]
  generalize ctype5A5 σ = c; fin_cases c <;> simp

private lemma A5_card_eq_60 : Fintype.card A5Subgroup = 60 := by
  have hf := S5_class_filter_eq
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ A5Subgroup) =
      L_S5_0.toFinset ∪ L_S5_2.toFinset ∪ L_S5_3.toFinset ∪ L_S5_6.toFinset ∪ L_S5_7.toFinset := by
    rw [← hf.1, ← hf.2.2.1, ← hf.2.2.2.1, ← hf.2.2.2.2.2.2.1, ← hf.2.2.2.2.2.2.2.1]
    ext σ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, A5_class_iff]; tauto
  have hdisj : ∀ a b : Fin 8, a ≠ b →
      Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = a))
               (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = b)) := fun a b hab => by
    rw [Finset.disjoint_left]; intro σ ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  rw [Fintype.card_subtype, hfilt, ← hf.1, ← hf.2.2.1, ← hf.2.2.2.1, ← hf.2.2.2.2.2.2.1, ← hf.2.2.2.2.2.2.2.1]
  rw [Finset.card_union_of_disjoint (by simp [hdisj]),
      Finset.card_union_of_disjoint (by simp [hdisj]),
      Finset.card_union_of_disjoint (by simp [hdisj]),
      Finset.card_union_of_disjoint (hdisj 0 2 (by decide)),
      hf.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
      List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.1,
      List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.1,
      List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.1,
      List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  rfl

private def evalWordA5 : List Bool → Equiv.Perm (Fin 5)
  | [] => 1
  | false :: t => mkP5 1 2 0 3 4 * evalWordA5 t
  | true :: t => mkP5 1 2 3 4 0 * evalWordA5 t

private def L_A5_words : List (List Bool) :=
  [[], [false], [true], [false, false], [true, false], [false, true], [true, true],
   [true, false, false], [false, true, false], [true, true, false], [false, false, true],
   [true, false, true], [false, true, true], [true, true, true], [false, true, false, false],
   [true, true, false, false], [false, false, true, false], [true, false, true, false],
   [true, true, true, false], [true, false, false, true], [false, true, false, true],
   [true, true, false, true], [false, false, true, true], [true, false, true, true],
   [false, true, true, true], [true, true, true, true], [false, false, true, false, false],
   [true, false, true, false, false], [true, false, false, true, false], [false, true, false, true, false],
   [true, true, false, true, false], [false, true, true, true, false], [true, true, true, true, false],
   [true, true, false, false, true], [false, false, true, false, true], [true, false, true, false, true],
   [true, true, true, false, true], [true, false, false, true, true], [true, false, true, true, true],
   [false, true, true, true, true], [false, true, false, true, false, false],
   [true, true, false, true, false, false], [true, true, false, false, true, false],
   [false, false, true, false, true, false], [true, true, true, false, true, false],
   [true, false, true, true, true, false], [true, false, false, true, false, true],
   [true, true, false, true, false, true], [false, true, true, true, false, true],
   [true, true, true, true, false, true], [true, false, true, true, true, true],
   [true, true, true, false, true, false, false], [true, false, false, true, false, true, false],
   [false, true, true, true, false, true, false], [true, true, true, true, false, true, false],
   [true, true, false, false, true, false, true], [true, true, true, false, true, false, true],
   [false, true, true, true, false, true, false, false], [true, true, true, true, false, true, false, false],
   [true, true, false, false, true, false, true, false]]

private lemma A5_eq_closure : A5Subgroup = Subgroup.closure {mkP5 1 2 0 3 4, mkP5 1 2 3 4 0} := by
  have heval_mem : ∀ w : List Bool, evalWordA5 w ∈ Subgroup.closure {mkP5 1 2 0 3 4, mkP5 1 2 3 4 0} := by
    intro w; induction w with
    | nil => exact Subgroup.one_mem _
    | cons b t ih =>
      cases b
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
  have hcl_le : Subgroup.closure {mkP5 1 2 0 3 4, mkP5 1 2 3 4 0} ≤ A5Subgroup := by
    rw [Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> (change Equiv.Perm.sign _ = 1; decide)
  have hnd : (L_A5_words.map evalWordA5).Nodup := by decide
  have hsub : (L_A5_words.map evalWordA5).toFinset ⊆ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ A5Subgroup) := by
    intro σ hσ
    rcases List.mem_map.mp (List.mem_toFinset.mp hσ) with ⟨w, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl_le (heval_mem w)⟩
  have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ A5Subgroup)).card ≤
      (L_A5_words.map evalWordA5).toFinset.card := by
    rw [← Fintype.card_subtype, A5_card_eq_60, List.toFinset_card_of_nodup hnd]; decide
  have hEqF := Finset.eq_of_subset_of_card_le hsub hcard_eq
  apply le_antisymm _ hcl_le
  intro σ hσ
  have hmem : σ ∈ (L_A5_words.map evalWordA5).toFinset := by
    rw [hEqF]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨w, _, rfl⟩
  exact heval_mem w

/-- `6 × 3` intertwiner `Qa(s)` inside `Λ²(std_5)` for `s : ℂ` with `s² = 5` (gives `χ_{3a}` at `√5`, `χ_{3b}` at `-√5`). -/
noncomputable def QaMat (s : ℂ) : Matrix (Fin 6) (Fin 3) ℂ :=
  Matrix.of ![
    ![1, 0, 0],
    ![0, 1, 0],
    ![0, 0, 1],
    ![(1 - s) / 4, (-1 - s) / 4, -s / 2],
    ![(1 + s) / 4, s / 2, (-1 + s) / 4],
    ![-s / 2, (1 - s) / 4, (-1 - s) / 4]]

def PaMat : Matrix (Fin 3) (Fin 6) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

noncomputable def repA5_3Fun (s : ℂ) (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 3) (Fin 3) ℂ :=
  PaMat * ((extSq4 (stdMat5Z σ)).map (Int.cast : ℤ → ℂ)) * QaMat s

private lemma Pa_Qa_eq_one (s : ℂ) : PaMat * QaMat s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PaMat, QaMat, Matrix.mul_apply, Fin.sum_univ_six]

private lemma extSq4_e : extSq4 (stdMat5Z (mkP5 0 1 2 3 4)) =
    Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
                ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] := by decide

private lemma extSq4_d2 : extSq4 (stdMat5Z (mkP5 1 0 3 2 4)) =
    Matrix.of ![![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0],
                ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1]] := by decide

private lemma extSq4_c3 : extSq4 (stdMat5Z (mkP5 1 2 0 3 4)) =
    Matrix.of ![![0, -1, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 1],
                ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]] := by decide

private lemma extSq4_c5a : extSq4 (stdMat5Z (mkP5 1 2 3 4 0)) =
    Matrix.of ![![1, 1, 1, 0, 0, 0], ![-1, 0, 0, 1, 1, 0], ![0, -1, 0, -1, 0, 1],
                ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]] := by decide

private lemma extSq4_c5b : extSq4 (stdMat5Z (mkP5 2 3 4 0 1)) =
    Matrix.of ![![0, 0, 1, 0, 1, 1], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, -1, 0],
                ![1, 1, 1, 0, 0, 0], ![-1, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 0, 0]] := by decide

private lemma extSq4_intertwine_A5 (s : ℂ) (hs : s ^ 2 = 5) (σ : Equiv.Perm (Fin 5)) (hσ : σ ∈ A5Subgroup) :
    ((extSq4 (stdMat5Z σ)).map (Int.cast : ℤ → ℂ)) * QaMat s = QaMat s * repA5_3Fun s σ := by
  let E (g : Equiv.Perm (Fin 5)) : Matrix (Fin 6) (Fin 6) ℂ := (extSq4 (stdMat5Z g)).map (Int.cast : ℤ → ℂ)
  have hE1 : E 1 = 1 := by
    simp only [E, stdMat5Z_one, extSq4_one]; ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hEmul : ∀ x y : Equiv.Perm (Fin 5), E (x * y) = E x * E y := fun x y => by
    simp only [E, stdMat5Z_mul, extSq4_mul]; ext i j; simp [Matrix.mul_apply]
  have hgen3 : E (mkP5 1 2 0 3 4) * QaMat s = QaMat s * repA5_3Fun s (mkP5 1 2 0 3 4) := by
    ext i j
    simp only [E, repA5_3Fun, extSq4_c3]
    fin_cases i <;> fin_cases j
    all_goals
      simp only [PaMat, QaMat, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_six, Fin.sum_univ_three]
      norm_num
    all_goals ring_nf
    all_goals (rw [hs]; ring)
  have hgen5 : E (mkP5 1 2 3 4 0) * QaMat s = QaMat s * repA5_3Fun s (mkP5 1 2 3 4 0) := by
    ext i j
    simp only [E, repA5_3Fun, extSq4_c5a]
    fin_cases i <;> fin_cases j
    all_goals
      simp only [PaMat, QaMat, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_six, Fin.sum_univ_three]
      norm_num
    all_goals ring_nf
    all_goals (rw [hs]; ring)
  have hmul_step : ∀ x y : Equiv.Perm (Fin 5),
      E x * QaMat s = QaMat s * repA5_3Fun s x →
      E y * QaMat s = QaMat s * repA5_3Fun s y →
      E (x * y) * QaMat s = QaMat s * repA5_3Fun s (x * y) := by
    intro x y hx hy
    have hR : repA5_3Fun s (x * y) = repA5_3Fun s x * repA5_3Fun s y := by
      unfold repA5_3Fun
      change PaMat * E (x * y) * QaMat s = _
      rw [hEmul, Matrix.mul_assoc PaMat, Matrix.mul_assoc (E x), hy,
        ← Matrix.mul_assoc (E x), hx, ← Matrix.mul_assoc PaMat, ← Matrix.mul_assoc PaMat,
        Pa_Qa_eq_one, Matrix.one_mul]
      rfl
    rw [hEmul, Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hR]
  have hpow_step : ∀ (x : Equiv.Perm (Fin 5)) (n : ℕ),
      E x * QaMat s = QaMat s * repA5_3Fun s x →
      E (x ^ n) * QaMat s = QaMat s * repA5_3Fun s (x ^ n) := by
    intro x n hx
    induction n with
    | zero =>
      simp only [pow_zero, repA5_3Fun]
      change E 1 * QaMat s = QaMat s * (PaMat * E 1 * QaMat s)
      rw [hE1, Matrix.one_mul, Matrix.mul_one, Pa_Qa_eq_one, Matrix.mul_one]
    | succ r ih => rw [pow_succ]; exact hmul_step (x ^ r) x ih hx
  rw [A5_eq_closure] at hσ
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hσ
  · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hgen3
    · exact hgen5
  · simp only [repA5_3Fun]
    change E 1 * QaMat s = QaMat s * (PaMat * E 1 * QaMat s)
    rw [hE1, Matrix.one_mul, Matrix.mul_one, Pa_Qa_eq_one, Matrix.mul_one]
  · intro x y _ _ hx hy; exact hmul_step x y hx hy
  · intro x _ hx
    have hord : x ^ 120 = 1 := by
      have hcard : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
      simpa [hcard] using pow_card_eq_one (x := x)
    have hinv : x⁻¹ = x ^ 119 := by
      have h1 : x * x ^ 119 = 1 := by rw [← pow_succ']; exact hord
      exact inv_eq_of_mul_eq_one_right h1
    rw [hinv]; exact hpow_step x 119 hx

/-- The two 3-dimensional icosahedral irreducible representations of `A_5` (`s = √5` and `s = -√5`). -/
noncomputable def repA5_3 (s : ℂ) (hs : s ^ 2 = 5) : A5Subgroup →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun σ := repA5_3Fun s σ.1
  map_one' := by
    simp only [repA5_3Fun, Subgroup.coe_one, stdMat5Z_one, extSq4_one]
    have h1 : ((1 : Matrix (Fin 6) (Fin 6) ℤ).map (Int.cast : ℤ → ℂ)) = 1 := by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [h1, Matrix.mul_one, Pa_Qa_eq_one]
  map_mul' σ τ := by
    change PaMat * ((extSq4 (stdMat5Z (σ.1 * τ.1))).map (Int.cast : ℤ → ℂ)) * QaMat s = _
    have hEmul : ((extSq4 (stdMat5Z (σ.1 * τ.1))).map (Int.cast : ℤ → ℂ)) =
        ((extSq4 (stdMat5Z σ.1)).map (Int.cast : ℤ → ℂ)) * ((extSq4 (stdMat5Z τ.1)).map (Int.cast : ℤ → ℂ)) := by
      rw [stdMat5Z_mul, extSq4_mul]; ext i j; simp [Matrix.mul_apply]
    rw [hEmul, Matrix.mul_assoc PaMat, Matrix.mul_assoc, extSq4_intertwine_A5 s hs τ.1 τ.2,
      ← Matrix.mul_assoc ((extSq4 (stdMat5Z σ.1)).map _), extSq4_intertwine_A5 s hs σ.1 σ.2,
      ← Matrix.mul_assoc PaMat, ← Matrix.mul_assoc PaMat, Pa_Qa_eq_one, Matrix.one_mul]

private def cA5 (σ : Equiv.Perm (Fin 5)) : Fin 5 :=
  match ctype5A5 σ with
  | 0 => 0 | 2 => 1 | 3 => 2 | 6 => 3 | 7 => 4 | _ => 0

private def repA5Elem : Fin 5 → Equiv.Perm (Fin 5) :=
  ![mkP5 0 1 2 3 4, mkP5 1 0 3 2 4, mkP5 1 2 0 3 4, mkP5 1 2 3 4 0, mkP5 2 3 4 0 1]

private def conjA5 (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 5) :=
  let g := conjS5 σ
  match ctype5A5 σ with
  | 0 => 1
  | 2 => if Equiv.Perm.sign g = 1 then g else g * mkP5 1 0 2 3 4
  | 3 => if Equiv.Perm.sign g = 1 then g else g * mkP5 0 1 2 4 3
  | 6 => g
  | 7 => g * mkP5 0 3 1 4 2
  | _ => 1

private lemma A5_conj_repElem (x : Equiv.Perm (Fin 5)) (hx : Equiv.Perm.sign x = 1) :
    ∃ g : Equiv.Perm (Fin 5), Equiv.Perm.sign g = 1 ∧ g * repA5Elem (cA5 x) * g⁻¹ = x := by
  refine ⟨conjA5 x, ?_⟩
  have h : ∀ y : Equiv.Perm (Fin 5), Equiv.Perm.sign y = 1 →
      Equiv.Perm.sign (conjA5 y) = 1 ∧ conjA5 y * repA5Elem (cA5 y) * (conjA5 y)⁻¹ = y := by decide
  exact h x hx

private lemma repChar_A5_3 (s : ℂ) (hs : s ^ 2 = 5) (σ : A5Subgroup) :
    repChar (repA5_3 s hs) σ =
      match cA5 σ.1 with
      | 0 => 3
      | 1 => -1
      | 2 => 0
      | 3 => (1 + s) / 2
      | 4 => (1 - s) / 2 := by
  have hrep_in : ∀ k : Fin 5, repA5Elem k ∈ A5Subgroup := fun k => by
    fin_cases k <;> (change Equiv.Perm.sign _ = 1; decide)
  obtain ⟨g, hg, hgx⟩ := A5_conj_repElem σ.1 σ.2
  have hEq : (⟨g, hg⟩ : A5Subgroup) * ⟨repA5Elem (cA5 σ.1), hrep_in (cA5 σ.1)⟩ * (⟨g, hg⟩ : A5Subgroup)⁻¹ = σ :=
    Subtype.ext hgx
  conv_lhs => rw [← hEq]
  rw [repChar_conj]
  generalize cA5 σ.1 = c
  fin_cases c
  · change (PaMat * ((extSq4 (stdMat5Z (mkP5 0 1 2 3 4))).map (Int.cast : ℤ → ℂ)) * QaMat s).trace = 3
    rw [extSq4_e]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_six,
      PaMat, QaMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · change (PaMat * ((extSq4 (stdMat5Z (mkP5 1 0 3 2 4))).map (Int.cast : ℤ → ℂ)) * QaMat s).trace = -1
    rw [extSq4_d2]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_six,
      PaMat, QaMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  · change (PaMat * ((extSq4 (stdMat5Z (mkP5 1 2 0 3 4))).map (Int.cast : ℤ → ℂ)) * QaMat s).trace = 0
    rw [extSq4_c3]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_six,
      PaMat, QaMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · change (PaMat * ((extSq4 (stdMat5Z (mkP5 1 2 3 4 0))).map (Int.cast : ℤ → ℂ)) * QaMat s).trace = (1 + s) / 2
    rw [extSq4_c5a]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_six,
      PaMat, QaMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  · change (PaMat * ((extSq4 (stdMat5Z (mkP5 2 3 4 0 1))).map (Int.cast : ℤ → ℂ)) * QaMat s).trace = (1 - s) / 2
    rw [extSq4_c5b]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_six,
      PaMat, QaMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring

/-- Complete character-completeness theorem for `A_5`: EVERY irreducible representation `ρ` of `A_5`
satisfies `(immanant A5Subgroup (repChar ρ) B).re ≤ d * (permanent B).re`! -/
theorem A5_irred_corr
    {d : ℕ} (ρ : A5Subgroup →* Matrix (Fin d) (Fin d) ℂ) (hρ : IsIrredMatrixRep ρ)
    {B : Matrix (Fin 5) (Fin 5) ℂ} (hB : B.PosSemidef) (hdiag : ∀ i, B i i = 1) :
    (immanant A5Subgroup (repChar ρ) B).re ≤ (d : ℝ) * (permanent B).re := by
  let incl : A5Subgroup →* (⊤ : Subgroup (Equiv.Perm (Fin 5))) :=
    { toFun := fun σ => ⟨σ.1, Subgroup.mem_top _⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs5 : s5 ^ 2 = 5 := by
    change ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = ((5 : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  have hms5 : (-s5) ^ 2 = 5 := by rw [neg_sq]; exact hs5
  let degs : Fin 5 → ℕ := ![1, 4, 5, 3, 3]
  let reps : ∀ i : Fin 5, A5Subgroup →* Matrix (Fin (degs i)) (Fin (degs i)) ℂ :=
    fun i => match i with
      | 0 => repS5_5.comp incl
      | 1 => repS5_41.comp incl
      | 2 => repS5_32.comp incl
      | 3 => repA5_3 s5 hs5
      | 4 => repA5_3 (-s5) hms5
  have hrep0 : ∀ σ : A5Subgroup, repChar (reps 0) σ = repChar repS5_5 (incl σ) := fun _ => rfl
  have hrep1 : ∀ σ : A5Subgroup, repChar (reps 1) σ = repChar repS5_41 (incl σ) := fun _ => rfl
  have hrep2 : ∀ σ : A5Subgroup, repChar (reps 2) σ = repChar repS5_32 (incl σ) := fun _ => rfl
  have hrep3 : ∀ σ : A5Subgroup, repChar (reps 3) σ = repChar (repA5_3 s5 hs5) σ := fun _ => rfl
  have hrep4 : ∀ σ : A5Subgroup, repChar (reps 4) σ = repChar (repA5_3 (-s5) hms5) σ := fun _ => rfl
  have hA5_class_iff := A5_class_iff
  have hct_eq : ∀ σ : A5Subgroup,
      (cA5 σ.1 = 0 → ctype5 σ.1 = 0) ∧ (cA5 σ.1 = 1 → ctype5 σ.1 = 2) ∧
      (cA5 σ.1 = 2 → ctype5 σ.1 = 3) ∧ (cA5 σ.1 = 3 → ctype5 σ.1 = 6) ∧ (cA5 σ.1 = 4 → ctype5 σ.1 = 6) := by
    intro σ
    have hmem := (hA5_class_iff σ.1).mp σ.2
    unfold cA5 ctype5
    rcases hmem with h | h | h | h | h <;> simp [h]
  -- Parseval on `A_5` (`1² + 4² + 5² + 3² + 3² = 60 = |A_5|`)!
  have hparseval : ∀ f : A5Subgroup → ℂ, (∀ g h, f (g * h * g⁻¹) = f h) →
      ∑ i : Fin 5, Complex.normSq (charInner f (repChar (reps i))) =
        (Fintype.card A5Subgroup : ℝ)⁻¹ * ∑ g, Complex.normSq (f g) := by
    intro f hcf
    let repA : Fin 5 → Equiv.Perm (Fin 5) := repA5Elem
    have hrep_in : ∀ k : Fin 5, repA k ∈ A5Subgroup := fun k => by
      fin_cases k <;> (change Equiv.Perm.sign _ = 1; decide)
    have hf_const : ∀ σ : A5Subgroup, f σ = f ⟨repA (cA5 σ.1), hrep_in (cA5 σ.1)⟩ := by
      intro σ; obtain ⟨g, hg, hgx⟩ := A5_conj_repElem σ.1 σ.2
      have h1 := hcf ⟨g, hg⟩ ⟨repA (cA5 σ.1), hrep_in (cA5 σ.1)⟩
      have hEq : (⟨g, hg⟩ : A5Subgroup) * ⟨repA (cA5 σ.1), hrep_in (cA5 σ.1)⟩ * (⟨g, hg⟩ : A5Subgroup)⁻¹ = σ :=
        Subtype.ext hgx
      rw [hEq] at h1; exact h1
    let z : Fin 5 → ℂ := fun k => f ⟨repA k, hrep_in k⟩
    have hfib_eq : ∀ (k : Fin 5) (c8 : Fin 8),
        ((k = 0 ∧ c8 = 0) ∨ (k = 1 ∧ c8 = 2) ∨ (k = 2 ∧ c8 = 3) ∨ (k = 3 ∧ c8 = 6) ∨ (k = 4 ∧ c8 = 7)) →
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = k) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => ctype5A5 σ = c8) := by
      intro k c8 hkc; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsgn : Equiv.Perm.sign σ = 1 ↔ ctype5A5 σ = 0 ∨ ctype5A5 σ = 2 ∨ ctype5A5 σ = 3 ∨ ctype5A5 σ = 6 ∨ ctype5A5 σ = 7 :=
        A5_class_iff σ
      rw [hsgn, cA5]
      rcases hkc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (generalize ctype5A5 σ = c; fin_cases c <;> simp)
    have hfib :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = 0)).card = 1 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = 1)).card = 15 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = 2)).card = 20 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = 3)).card = 12 ∧
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = 4)).card = 12 := by
      have hf := S5_class_filter_eq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hfib_eq 0 0 (by simp), hf.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hfib_eq 1 2 (by simp), hf.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hfib_eq 2 3 (by simp), hf.2.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hfib_eq 3 6 (by simp), hf.2.2.2.2.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [hfib_eq 4 7 (by simp), hf.2.2.2.2.2.2.2.1, List.toFinset_card_of_nodup hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
    have hcard : Fintype.card A5Subgroup = 60 := A5_card_eq_60
    have hsum_A5 : ∀ F : A5Subgroup → ℂ, (∀ σ, F σ = F ⟨repA (cA5 σ.1), hrep_in (cA5 σ.1)⟩) →
        ∑ σ : A5Subgroup, F σ =
          F ⟨repA 0, hrep_in 0⟩ + 15 * F ⟨repA 1, hrep_in 1⟩ + 20 * F ⟨repA 2, hrep_in 2⟩ +
          12 * F ⟨repA 3, hrep_in 3⟩ + 12 * F ⟨repA 4, hrep_in 4⟩ := by
      intro F hF
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : A5Subgroup => cA5 σ.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      have hconst : ∀ k : Fin 5,
          ∑ σ ∈ Finset.univ.filter (fun σ : A5Subgroup => cA5 σ.1 = k), F σ =
            ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = k)).card : ℂ) *
              F ⟨repA k, hrep_in k⟩ := by
        intro k
        have hce : (Finset.univ.filter (fun σ : A5Subgroup => cA5 σ.1 = k)).card =
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => Equiv.Perm.sign σ = 1 ∧ cA5 σ = k)).card := by
          refine Finset.card_nbij Subtype.val
            (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2, (Finset.mem_filter.mp hσ).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩, rfl⟩)
        rw [Finset.sum_congr rfl (fun σ hσ => by rw [hF σ, (Finset.mem_filter.mp hσ).2]),
            Finset.sum_const, nsmul_eq_mul, hce]
      simp_rw [hconst, Fin.sum_univ_five, hfib.1, hfib.2.1, hfib.2.2.1, hfib.2.2.2.1, hfib.2.2.2.2]
      push_cast; ring
    have hsum_R : ∑ g : A5Subgroup, Complex.normSq (f g) =
        Complex.normSq (z 0) + 15 * Complex.normSq (z 1) + 20 * Complex.normSq (z 2) +
        12 * Complex.normSq (z 3) + 12 * Complex.normSq (z 4) := by
      have hC := hsum_A5 (fun g => ((Complex.normSq (f g) : ℝ) : ℂ)) (fun σ => by rw [hf_const σ])
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hre
    have hcA_rep : ∀ k : Fin 5, cA5 (repA k) = k := by decide
    have hinner : ∀ (i : Fin 5) (w : Fin 5 → ℝ),
        (∀ σ : A5Subgroup, repChar (reps i) σ = ((w (cA5 σ.1) : ℝ) : ℂ)) →
        charInner f (repChar (reps i)) =
          (((60 : ℝ)⁻¹ : ℝ) : ℂ) * (w 0 * z 0 + 15 * w 1 * z 1 + 20 * w 2 * z 2 + 12 * w 3 * z 3 + 12 * w 4 * z 4) := by
      intro i w hw; unfold charInner; rw [hcard]
      have hinv60 : ((60 : ℕ) : ℂ)⁻¹ = (((60 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv60]; congr 1
      rw [hsum_A5 (fun σ => f σ * starRingEnd ℂ (repChar (reps i) σ)) (fun σ => by
        rw [hf_const σ, hw σ, hw ⟨repA (cA5 σ.1), hrep_in (cA5 σ.1)⟩, hcA_rep])]
      simp only [hw, hcA_rep, Complex.conj_ofReal]; dsimp [z]; ring
    have hi0 := hinner 0 ![1, 1, 1, 1, 1] (fun σ => by
      rw [hrep0, repChar_S5_5 (incl σ)]
      change ((![(1 : ℝ), 1, 1, 1, 1, 1, 1] (ctype5 σ.1) : ℝ) : ℂ) = _
      rcases (hA5_class_iff σ.1).mp σ.2 with h | h | h | h | h <;> simp [ctype5, cA5, h])
    have hi1 := hinner 1 ![4, 0, 1, -1, -1] (fun σ => by
      rw [hrep1, repChar_S5_41 (incl σ)]
      change ((![(4 : ℝ), 2, 0, 1, -1, 0, -1] (ctype5 σ.1) : ℝ) : ℂ) = _
      rcases (hA5_class_iff σ.1).mp σ.2 with h | h | h | h | h <;> simp [ctype5, cA5, h])
    have hi2 := hinner 2 ![5, 1, -1, 0, 0] (fun σ => by
      rw [hrep2, repChar_S5_32 (incl σ)]
      change ((![(5 : ℝ), 1, 1, -1, 1, -1, 0] (ctype5 σ.1) : ℝ) : ℂ) = _
      rcases (hA5_class_iff σ.1).mp σ.2 with h | h | h | h | h <;> simp [ctype5, cA5, h])
    have hi3 := hinner 3 ![3, -1, 0, (1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2] (fun σ => by
      rw [hrep3, repChar_A5_3 s5 hs5 σ]; generalize cA5 σ.1 = c; fin_cases c <;> simp [s5])
    have hi4 := hinner 4 ![3, -1, 0, (1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2] (fun σ => by
      rw [hrep4, repChar_A5_3 (-s5) hms5 σ]; generalize cA5 σ.1 = c; fin_cases c <;> simp [s5, sub_eq_add_neg])
    have hnsq5 : ∀ (a0 a1 a2 a3 a4 : ℝ),
        Complex.normSq ((((60 : ℝ)⁻¹ : ℝ) : ℂ) *
          (((a0 : ℝ) : ℂ) * z 0 + 15 * ((a1 : ℝ) : ℂ) * z 1 + 20 * ((a2 : ℝ) : ℂ) * z 2 +
            12 * ((a3 : ℝ) : ℂ) * z 3 + 12 * ((a4 : ℝ) : ℂ) * z 4)) =
          (1 / 3600 : ℝ) *
            ((a0 * (z 0).re + 15 * a1 * (z 1).re + 20 * a2 * (z 2).re + 12 * a3 * (z 3).re + 12 * a4 * (z 4).re) ^ 2 +
             (a0 * (z 0).im + 15 * a1 * (z 1).im + 20 * a2 * (z 2).im + 12 * a3 * (z 3).im + 12 * a4 * (z 4).im) ^ 2) := by
      intro a0 a1 a2 a3 a4
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, mul_zero, sub_zero, add_zero]
      ring
    rw [Fin.sum_univ_five, hi0, hi1, hi2, hi3, hi4, hcard, hsum_R]
    simp only [hnsq5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.normSq_apply]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  obtain ⟨i, hi⟩ := irredChar_mem_of_parseval degs reps hparseval ρ hρ
  have hd_eq : d = degs i := by
    have h1 := congrFun hi 1; rw [repChar_one, repChar_one] at h1; exact_mod_cast h1
  rw [hi, hd_eq]
  -- Evaluate any `A_5` real class-function immanant via `sum_S5_A5_class_corr`!
  have himm_A5 : ∀ (χ : A5Subgroup → ℂ) (w : Fin 5 → ℝ),
      (∀ σ : A5Subgroup, χ σ = ((w (cA5 σ.1) : ℝ) : ℂ)) →
      (immanant A5Subgroup χ B).re =
        w 0 + w 1 * T22_5 B + w 2 * T3_5 B + w 3 * T5_a B + w 4 * T5_b B := by
    intro χ w hw
    let w8 : Fin 8 → ℝ := ![w 0, 0, w 1, w 2, 0, 0, w 3, w 4]
    have hsum_eq : immanant A5Subgroup χ B =
        ∑ σ : Equiv.Perm (Fin 5), ((w8 (ctype5A5 σ) : ℝ) : ℂ) * ∏ j : Fin 5, B j (σ j) := by
      unfold immanant
      have hfilt : ∑ σ : Equiv.Perm (Fin 5), ((w8 (ctype5A5 σ) : ℝ) : ℂ) * ∏ j : Fin 5, B j (σ j) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ A5Subgroup),
            ((w8 (ctype5A5 σ) : ℝ) : ℂ) * ∏ j : Fin 5, B j (σ j) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro σ _
        by_cases h : σ ∈ A5Subgroup
        · simp [h]
        · simp only [h, ↓reduceIte]
          have hnot := (hA5_class_iff σ).not.mp h
          have hw0 : w8 (ctype5A5 σ) = 0 := by
            generalize ctype5A5 σ = c at hnot ⊢; fin_cases c <;> simp_all [w8]
          simp [hw0]
      rw [hfilt]
      refine Finset.sum_nbij Subtype.val
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun σ _ => ?_)
      rw [hw σ]
      have hmatch : w (cA5 σ.1) = w8 (ctype5A5 σ.1) := by
        have hmem := (hA5_class_iff σ.1).mp σ.2
        unfold cA5 w8
        rcases hmem with h | h | h | h | h <;> simp [h]
      rw [hmatch]
    rw [hsum_eq, sum_S5_A5_class_corr hB.isHermitian hdiag w8]
    simp only [w8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  -- Index-2 Clifford average for `i ∈ {0, 1, 2}` (from `S_5`), and `P1 + |T5a/b| ≤ (4/5) T22` for `i ∈ {3, 4}`!
  have hsev := S5_seven_immanants_le_per5 hB hdiag
  have hper := permanent_fin5_corr hB.isHermitian hdiag
  have hL32 := lieb_3_2_sum hB hdiag
  have hbl := sum32_nonneg_blocks hB hdiag
  -- `P1`: `1 + (11/40) T2_5 + (1/5) T22_5 ≤ per_5`!
  have hP1 : 1 + (11 / 40 : ℝ) * T2_5 B + (1 / 5 : ℝ) * T22_5 B ≤ (permanent B).re := by
    linarith [hL32, hbl.2.2.2.2.1, hbl.2.2.2.2.2.1]
  have h5ab := abs_T5a_T5b_le hB hdiag
  have hsq5_lt : Real.sqrt 5 ≤ 9 / 4 := by
    have : (Real.sqrt 5) ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hsq5_gt : 1 ≤ Real.sqrt 5 := by
    have : (1 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hT22_nn : 0 ≤ T22_5 B := by
    dsimp only [T22_5, Mdiag_5, Mout_5, Min_5, yOfB]
    repeat first | exact yEntry_nonneg B _ _ | apply add_nonneg | apply mul_nonneg
  fin_cases i
  · -- `1` (average of `[5]` and `[1^5]`)
    change (immanant A5Subgroup (repChar (reps 0)) B).re ≤ ((1 : ℕ) : ℝ) * (permanent B).re
    rw [himm_A5 _ ![1, 1, 1, 1, 1] (fun σ => by
      rw [hrep0, repChar_S5_5 (incl σ)]
      change ((![(1 : ℝ), 1, 1, 1, 1, 1, 1] (ctype5 σ.1) : ℝ) : ℂ) = _
      rcases (hA5_class_iff σ.1).mp σ.2 with h | h | h | h | h <;> simp [ctype5, cA5, h])]
    have h1 := hsev.1; have h2 := hsev.2.1
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_5] at h1
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_11111] at h2
    simp only [T5_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one] at h1 h2 ⊢
    linarith
  · -- `χ_4` (average of `[4,1]` and `[2,1^3]`)
    change (immanant A5Subgroup (repChar (reps 1)) B).re ≤ ((4 : ℕ) : ℝ) * (permanent B).re
    rw [himm_A5 _ ![4, 0, 1, -1, -1] (fun σ => by
      rw [hrep1, repChar_S5_41 (incl σ)]
      change ((![(4 : ℝ), 2, 0, 1, -1, 0, -1] (ctype5 σ.1) : ℝ) : ℂ) = _
      rcases (hA5_class_iff σ.1).mp σ.2 with h | h | h | h | h <;> simp [ctype5, cA5, h])]
    have h1 := hsev.2.2.1; have h2 := hsev.2.2.2.1
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_41] at h1
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_2111] at h2
    simp only [T5_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat] at h1 h2 ⊢
    linarith
  · -- `χ_5` (average of `[3,2]` and `[2,2,1]`)
    change (immanant A5Subgroup (repChar (reps 2)) B).re ≤ ((5 : ℕ) : ℝ) * (permanent B).re
    rw [himm_A5 _ ![5, 1, -1, 0, 0] (fun σ => by
      rw [hrep2, repChar_S5_32 (incl σ)]
      change ((![(5 : ℝ), 1, 1, -1, 1, -1, 0] (ctype5 σ.1) : ℝ) : ℂ) = _
      rcases (hA5_class_iff σ.1).mp σ.2 with h | h | h | h | h <;> simp [ctype5, cA5, h])]
    have h1 := hsev.2.2.2.2.2.1; have h2 := hsev.2.2.2.2.2.2
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_32] at h1
    rw [immanant_S5_class_corr hB.isHermitian hdiag _ _ repChar_S5_221] at h2
    simp only [T5_5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat] at h1 h2 ⊢
    linarith
  · -- `χ_{3a}`
    change (immanant A5Subgroup (repChar (reps 3)) B).re ≤ ((3 : ℕ) : ℝ) * (permanent B).re
    rw [himm_A5 _ ![3, -1, 0, (1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2] (fun σ => by
      rw [hrep3, repChar_A5_3 s5 hs5 σ]; generalize cA5 σ.1 = c; fin_cases c <;> simp [s5])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    have ha := abs_le.mp h5ab.1
    have hb := abs_le.mp h5ab.2
    have hbound : ((1 + Real.sqrt 5) / 2) * T5_a B + ((1 - Real.sqrt 5) / 2) * T5_b B ≤
        (4 / 5 : ℝ) * Real.sqrt 5 * T22_5 B := by
      have h1 : ((1 + Real.sqrt 5) / 2) * T5_a B ≤ ((1 + Real.sqrt 5) / 2) * ((4 / 5 : ℝ) * T22_5 B) :=
        mul_le_mul_of_nonneg_left ha.2 (by linarith)
      have h2 : ((1 - Real.sqrt 5) / 2) * T5_b B ≤ ((Real.sqrt 5 - 1) / 2) * ((4 / 5 : ℝ) * T22_5 B) := by
        have := mul_le_mul_of_nonneg_left (show -T5_b B ≤ (4 / 5 : ℝ) * T22_5 B by linarith [hb.1])
          (show 0 ≤ (Real.sqrt 5 - 1) / 2 by linarith)
        linarith
      linarith
    nlinarith [hbl.2.2.2.2.2.2.2]
  · -- `χ_{3b}`
    change (immanant A5Subgroup (repChar (reps 4)) B).re ≤ ((3 : ℕ) : ℝ) * (permanent B).re
    rw [himm_A5 _ ![3, -1, 0, (1 - Real.sqrt 5) / 2, (1 + Real.sqrt 5) / 2] (fun σ => by
      rw [hrep4, repChar_A5_3 (-s5) hms5 σ]
      generalize cA5 σ.1 = c; fin_cases c <;> simp [s5, sub_eq_add_neg])]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
    have ha := abs_le.mp h5ab.1
    have hb := abs_le.mp h5ab.2
    have hbound : ((1 - Real.sqrt 5) / 2) * T5_a B + ((1 + Real.sqrt 5) / 2) * T5_b B ≤
        (4 / 5 : ℝ) * Real.sqrt 5 * T22_5 B := by
      have h1 : ((1 + Real.sqrt 5) / 2) * T5_b B ≤ ((1 + Real.sqrt 5) / 2) * ((4 / 5 : ℝ) * T22_5 B) :=
        mul_le_mul_of_nonneg_left hb.2 (by linarith)
      have h2 : ((1 - Real.sqrt 5) / 2) * T5_a B ≤ ((Real.sqrt 5 - 1) / 2) * ((4 / 5 : ℝ) * T22_5 B) := by
        have := mul_le_mul_of_nonneg_left (show -T5_a B ≤ (4 / 5 : ℝ) * T22_5 B by linarith [ha.1])
          (show 0 ≤ (Real.sqrt 5 - 1) / 2 by linarith)
        linarith
      linarith
    nlinarith [hbl.2.2.2.2.2.2.2]

end LiebSubgroup
