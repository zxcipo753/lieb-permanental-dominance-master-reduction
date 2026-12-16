module

public import LiebMasterReductionLean.LevelOperator
public import LiebMasterReductionLean.InitialCuts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Subpack
open Real Barrier Nested Route
open scoped Matrix.Norms.L2Operator
variable {a b d : ℕ} {A : Pack a b} {X : Lists d a b} {L : Matrix (Fin b) (Fin b) ℝ}
variable {S : Finset (Fin b)}
def idx (S : Finset (Fin b)) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

def put (S : Finset (Fin b)) (i : Fin S.card) : Fin b := (idx S i).val
def roots (S : Finset (Fin b)) (r : Fin S.card × Fin a) := (put S r.1,r.2)
def slice (X : Lists d a b) (S : Finset (Fin b)) : Lists d a S.card :=
  X.submatrix id (roots S)
def price (L : Matrix (Fin b) (Fin b) ℝ) (S : Finset (Fin b)) :=
  L.submatrix (put S) (put S)
def sub (A : Pack a b) (S : Finset (Fin b)) : Pack a S.card :=
  A.submatrix (roots S) (roots S)

theorem injective (S : Finset (Fin b)) : Function.Injective (put S) :=
  Subtype.val_injective.comp (idx S).injective

theorem gram (X : Lists d a b) (S : Finset (Fin b)) :
    (slice X S)ᴴ * slice X S = sub (Xᴴ*X) S :=
  Matrix.submatrix_mul_equiv Xᴴ X (roots S) (Equiv.refl _) (roots S)

theorem sub_unit (hu : ∀ r, A r r = 1) (S : Finset (Fin b)) (r) : sub A S r r = 1 :=
  hu (roots S r)

theorem sub_block (A : Pack a b) (S : Finset (Fin b)) (i j) :
    block (sub A S) i j = block A (put S i) (put S j) := rfl

theorem reciprocal_sub (X : Lists d a b) (S : Finset (Fin b)) (i j) :
    reciprocal (slice X S) i j = reciprocal X (put S i) (put S j) := rfl

theorem value_sub (A : Pack a b) (S : Finset (Fin b)) :
    (sub A S).permanent.re = packetValue A S := by
  rw [packetValue,← mixed_reindex A _ _ ((idx S).prodCongr (Equiv.refl _))
      ((idx S).prodCongr (Equiv.refl _)),mixed_eq]
  rfl

theorem price_sub (L : Matrix (Fin b) (Fin b) ℝ) (S : Finset (Fin b)) :
    (price L S).permanent = part L S :=
  perm_reindex (restrict L S) (idx S)

end Subpack
end Lieb
