module

public import LiebMasterReductionLean.Exterior

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Padding
variable {a b c : ℕ}

def index (a b c : ℕ) :
    (Fin (b+c) × Fin a) ≃ (Fin b × Fin a) ⊕ (Fin c × Fin a) :=
  (finSumFinEquiv.symm.prodCongr (Equiv.refl (Fin a))).trans (Equiv.sumProdDistrib _ _ _)

def extend (A : Pack a b) (c : ℕ) : Pack a (b+c) :=
  (Direct A (1 : Pack a c)).submatrix (index a b c) (index a b c)

theorem positive {A : Pack a b} (hp : A.PosSemidef) (c : ℕ) :
    (extend A c).PosSemidef :=
  (direct_psd hp (PosSemidef.one : (1 : Pack a c).PosSemidef)).submatrix _

theorem permanent_eq {A : Pack a b} (hp : A.PosSemidef) (c : ℕ) :
    (extend A c).permanent = A.permanent := by
  rw [extend,perm_reindex,direct_permanent hp PosSemidef.one,permanent_one,mul_one]

theorem apply_index (i : Fin b ⊕ Fin c) (r : Fin a) :
    index a b c (finSumFinEquiv i, r) = Equiv.sumProdDistrib _ _ _ (i,r) := by
  simp [index]

theorem left (A : Pack a b) (i j : Fin b) :
    block (extend A c) (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = block A i j := by
  ext r s
  simp only [block,extend,submatrix_apply,apply_index]
  rfl

theorem across (A : Pack a b) (i : Fin b) (j : Fin c) :
    block (extend A c) (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) = 0 := by
  ext r s
  simp only [block,extend,submatrix_apply,apply_index]
  rfl

theorem back (A : Pack a b) (i : Fin c) (j : Fin b) :
    block (extend A c) (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = 0 := by
  ext r s
  simp only [block,extend,submatrix_apply,apply_index]
  rfl

theorem right (A : Pack a b) (i j : Fin c) :
    block (extend A c) (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) =
      if i = j then 1 else 0 := by
  ext r s
  simp only [block,extend,submatrix_apply,apply_index]
  change (1 : Pack a c) (i,r) (j,s) = _
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem inner [NeZero a] (A : Pack a b) (c : ℕ) :
    (prices (extend A c) permanent).submatrix finSumFinEquiv finSumFinEquiv =
      Direct (prices A permanent) (1 : Square c) := by
  ext i j
  cases i <;> cases j
  · exact congrArg permanent (left A _ _)
  · exact (congrArg permanent (across A _ _)).trans permanent_zero
  · exact (congrArg permanent (back A _ _)).trans permanent_zero
  next i j =>
    change (block _ _ _).permanent = (1 : Square c) i j
    rw [right,Matrix.one_apply]
    split <;> simp

end Padding
end Lieb
