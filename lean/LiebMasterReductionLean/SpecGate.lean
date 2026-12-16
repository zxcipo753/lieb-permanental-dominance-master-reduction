module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RepresentationTheory.Character
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Statements in Sections 1 and 4 of the manuscript

The propositions below are targets. The definitional checks at the end do not
assert their truth. Complex inequalities use the partial order on ℂ, so in
particular a real lower or upper bound forces the imaginary part to vanish.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

/-- Source-row convention of (1.1), including for non-real characters. -/
def term {I : Type} [Fintype I] (A : Matrix I I ℂ) (g : Perm I) : ℂ :=
  ∏ r, A r (g r)

def immanant {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    (χ : H → ℂ) (A : Matrix I I ℂ) : ℂ :=
  (χ 1)⁻¹ * ∑ g : H, χ g * term A g.val

/-- A nonempty finite index type has arbitrary degree n ≥ 1. No transitivity,
faithfulness of the representation, or rank assumption is imposed. -/
def Dominance : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (H : Subgroup (Perm I))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V), ρ.IsIrreducible →
    ∀ A : Matrix I I ℂ, A.PosSemidef →
      0 ≤ immanant ρ.character A ∧ immanant ρ.character A ≤ A.permanent

abbrev Pack (a b : ℕ) := Matrix (Fin b × Fin a) (Fin b × Fin a) ℂ
abbrev Square (a : ℕ) := Matrix (Fin a) (Fin a) ℂ

variable {a b : ℕ}

def block (A : Pack a b) (i j : Fin b) : Square a :=
  A.submatrix (Prod.mk i) (Prod.mk j)

def prices {R : Type} (A : Pack a b) (f : Square a → R) : Matrix (Fin b) (Fin b) R :=
  Matrix.of fun i j => f (block A i j)

def replaceDiag {R : Type} (M : Matrix (Fin b) (Fin b) R) (d : Fin b → R) :
    Matrix (Fin b) (Fin b) R :=
  Matrix.of fun i j => if i = j then d i else M i j

def packetP (A : Pack a b) (i : Fin b) : ℝ := (block A i i).permanent.re
def packetQ (A : Pack a b) (i : Fin b) : ℝ := ∏ r, (block A i i r r).re

def SignedBlocks : Prop :=
  ∀ a b : ℕ, (a = 2 ∨ a = 3 ∨ a = 4) → 8 ≤ b →
    ∀ A : Pack a b, A.PosSemidef → (prices A permanent).permanent ≤ A.permanent

/-- Theorem 1.1. No external results are included as assumptions here. -/
def EqualBlockReduction : Prop := Dominance ↔ SignedBlocks

def maxPD (C : Square a) : ℝ := max ‖C.permanent‖ ‖C.det‖
def fifth (C : Square a) : ℝ :=
  (‖(C.permanent + C.det) / 2‖ ^ 5 + ‖(C.permanent - C.det) / 2‖ ^ 5) ^ (1 / 5 : ℝ)

def allowance (A : Pack 5 b) (i : Fin b) : ℝ :=
  max (packetP A i ^ (3 / 5 : ℝ) * packetQ A i ^ (2 / 5 : ℝ)) (5 * packetP A i / 8)

def fifthDiag (A : Pack 5 b) (i : Fin b) : ℝ := fifth (block A i i)

def movingMax (A : Pack 5 b) (d : Fin b → ℝ) := replaceDiag (prices A maxPD) d

def fifthChain (A : Pack 5 b) (d : Fin b → ℝ) : Prop :=
  (prices A fifth).permanent ≤ (movingMax A d).permanent ∧
  ((movingMax A d).permanent : ℂ) ≤ A.permanent

/-- Theorem 1.2, including both chains and the entire closed diagonal interval. -/
def QuinticFifthNorm : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ A : Pack 5 b, A.PosSemidef →
    fifthChain A (fifthDiag A) ∧ fifthChain A (allowance A) ∧
    ∀ d : Fin b → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ allowance A i) →
      ((movingMax A d).permanent : ℂ) ≤ A.permanent

abbrev A4 := alternatingGroup (Fin 4)
abbrev V4 := alternatingGroup.kleinFour (Fin 4)

def lineSum {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    (χ : H →* ℂ) (C : Matrix I I ℂ) : ℂ :=
  ∑ g : H, χ g * term C g.val

def modulus (M : Square b) : Matrix (Fin b) (Fin b) ℝ := M.map (‖·‖)

def quarticChain (A : Pack 4 b) (M : Square b) (L : Matrix (Fin b) (Fin b) ℝ) : Prop :=
  0 ≤ M.permanent ∧ M.permanent ≤ ((modulus M).permanent : ℂ) ∧
  (modulus M).permanent ≤ L.permanent ∧ (L.permanent : ℂ) ≤ A.permanent

def alternatingPrice (A : Pack 4 b) (M : Square b) :=
  replaceDiag (modulus M) fun i => max (packetQ A i) (M i i).re

/-- Theorem 1.3. Requiring trivial restriction to V₄ implements inflation. -/
def AlternatingQuartic : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ A : Pack 4 b, A.PosSemidef →
    ∀ χ : A4 →* ℂ, χ ≠ 1 → (∀ g : V4, χ g.val = 1) →
    let M := prices A (lineSum χ)
    quarticChain A M (alternatingPrice A M)

/-- Setwise stabilizer of the partition {0,1} | {2,3}, allowing pair exchange. -/
def D8 : Subgroup (Perm (Fin 4)) where
  carrier := {g | ∀ i j, (g i).val / 2 = (g j).val / 2 ↔ i.val / 2 = j.val / 2}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {g h} hg hh i j := (hg (h i) (h j)).trans (hh i j)
  inv_mem' {g} hg i j := by simpa using (hg (g⁻¹ i) (g⁻¹ j)).symm

def pairSum (C : Square 4) : ℂ := ∑ g : D8, term C g.val
def pairAbs (C : Square 4) : ℝ := ∑ g : D8, ‖term C g.val‖

/-- Theorem 1.4. The eight absolute values are taken before summation. -/
def UnsignedTwoPair : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ A : Pack 4 b, A.PosSemidef →
    quarticChain A (prices A pairSum) (prices A pairAbs)

section Cuts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
abbrev Lists (d a b : ℕ) := Matrix (Fin d) (Fin b × Fin a) ℂ

def packet (X : Lists d a b) (i : Fin b) := X.submatrix id (Prod.mk i)

/-- The squared-root transforms in the reciprocal price are evaluated via their Gram matrices. -/
def reciprocal (X : Lists d a b) (i j : Fin b) : ℝ :=
  ⨅ D : {D : Square d // D.PosDef}, Real.sqrt
    (((packet X i)ᴴ * D.val * packet X i).permanent.re *
     ((packet X j)ᴴ * D.val⁻¹ * packet X j).permanent.re)

def rowEnergy (C : Square a) (r : Fin a) : ℝ := ∑ s, ‖C r s‖ ^ 2
def quarticB (A : Pack 4 b) (i : Fin b) : ℝ :=
  (∏ r, rowEnergy (block A i i) r) ^ (1 / 4 : ℝ)
def threshold (x : ℝ) := min (1 + 1.8 * (1 - x)) (1.18 + 0.38 * (0.90 - x))
def normalizedEdges (A : Pack 4 b) (L : Matrix (Fin b) (Fin b) ℝ) :=
  Matrix.of fun i j => if i = j then (0 : ℝ)
    else L i j / Real.sqrt (packetP A i * packetP A j)

/-- Theorem 4.1. Both alternatives use symmetric nonnegative prices. The
second has no row product, B, or diagonal lower bound beyond nonnegativity. -/
def NestedCuts : Prop :=
  ∀ d b : ℕ, 1 ≤ b → ∀ X : Lists d 4 b,
    let A := Xᴴ * X
    (∀ r, A r r = 1) →
    ∀ L : Matrix (Fin b) (Fin b) ℝ, L.IsSymm → (∀ i j, 0 ≤ L i j) →
    (∀ i, L i i ≤ packetP A i) → (∀ i j, i ≠ j → L i j ≤ reciprocal X i j) →
    (((∀ i, 1 ≤ L i i ∧
        let x := (L i i) ^ (-1 / 4 : ℝ)
        0.7825 ≤ x ∧ x ≤ 1 ∧ threshold x ≤ x ^ 2 * quarticB A i) ∧
      (∀ i j, i ≠ j → L i j ≤ Real.sqrt (L i i * L j j) ∧
        L i j ≤ ∏ r, Real.sqrt (rowEnergy (block A i j) r))) ∨
     ‖normalizedEdges A L‖ ≤ 7 / 10) →
    (L.permanent : ℂ) ≤ A.permanent

end Cuts

theorem master_spec : EqualBlockReduction =
    (Dominance ↔ ∀ a b : ℕ, (a = 2 ∨ a = 3 ∨ a = 4) → 8 ≤ b →
      ∀ A : Pack a b, A.PosSemidef →
        (Matrix.of fun i j => (A.submatrix (Prod.mk i) (Prod.mk j)).permanent).permanent ≤
        A.permanent) := rfl

theorem term_spec {I : Type} [Fintype I] (A : Matrix I I ℂ) (g : Perm I) :
    term A g = ∏ r, A r (g r) := rfl

theorem fifth_spec (C : Square 5) :
    fifth C = (‖(C.permanent + C.det) / 2‖ ^ 5 +
      ‖(C.permanent - C.det) / 2‖ ^ 5) ^ (1 / 5 : ℝ) := rfl

theorem pair_spec (A : Pack 4 b) (i j : Fin b) :
    prices A pairAbs i j = ∑ g : D8, ‖∏ r, A (i,r) (j,g.val r)‖ := rfl

theorem line_spec {H : Subgroup (Perm (Fin 4))} (A : Pack 4 b) (χ : H →* ℂ) (i j : Fin b) :
    prices A (lineSum χ) i j = ∑ g : H, χ g * ∏ r, A (i,r) (j,g.val r) := rfl

theorem immanant_spec {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ H V) (A : Matrix I I ℂ) :
    immanant ρ.character A =
      (LinearMap.trace ℂ V (ρ 1))⁻¹ * ∑ g : H, LinearMap.trace ℂ V (ρ g) *
        ∏ r, A r (g.val r) := rfl

theorem allowance_spec (A : Pack 5 b) (i : Fin b) :
    allowance A i = max ((block A i i).permanent.re ^ (3 / 5 : ℝ) *
      (∏ r, (A (i,r) (i,r)).re) ^ (2 / 5 : ℝ)) (5 * (block A i i).permanent.re / 8) := rfl

end Lieb
