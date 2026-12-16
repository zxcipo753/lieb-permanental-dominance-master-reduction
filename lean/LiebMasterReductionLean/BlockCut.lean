module

public import LiebMasterReductionLean.Cut
public import LiebMasterReductionLean.PairCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

theorem mixed_self {I : Type} [DecidableEq I] [Fintype I]
    {D : Type} [DecidableEq D] [Fintype D] (A : Matrix D D ℂ) (e : I ≃ D) :
    mixed A e e = A.permanent :=
  (mixed_eq A e e).trans (perm_reindex A e)

/-- Splitting the first packet is a literal concatenation of lists. -/
def separateFirst (a b : ℕ) : Fin a ⊕ (Fin b × Fin a) ≃ (Fin (b+1) × Fin a) where
  toFun := Sum.elim (Prod.mk 0) (fun p => (p.1.succ,p.2))
  invFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1
  left_inv z := by cases z <;> simp
  right_inv := by
    rintro ⟨i,r⟩
    cases i using Fin.cases <;> simp

def tailPackets (A : Pack a (b+1)) : Pack a b :=
  let f : Fin b × Fin a → Fin (b+1) × Fin a := fun p => (p.1.succ,p.2)
  A.submatrix f f

theorem first_packet_cut {A : Pack a (b+1)} (hA : A.PosSemidef) :
    (block A 0 0).permanent * (tailPackets A).permanent ≤ A.permanent := by
  have h := cut hA (Prod.mk 0) (fun p : Fin b × Fin a => (p.1.succ,p.2))
  rw [mixed_eq, mixed_eq] at h
  exact h.trans (mixed_self A (separateFirst a b)).le

theorem packet_product {A : Pack a b} (hA : A.PosSemidef) :
    (∏ i, (block A i i).permanent) ≤ A.permanent := by
  induction b with
  | zero => simp [permanent_isEmpty]
  | succ b ih =>
    rw [Fin.prod_univ_succ]
    exact (mul_le_mul_of_nonneg_left (ih (A := tailPackets A) (hA.submatrix _))
      (permanent_nonneg (block_psd hA 0))).trans (first_packet_cut hA)

theorem packet_product_real {A : Pack a b} (hA : A.PosSemidef) :
    ((∏ i, packetP A i : ℝ) : ℂ) ≤ A.permanent := by
  rw [Complex.ofReal_prod]
  refine le_trans (le_of_eq ?_) (packet_product hA)
  exact Finset.prod_congr rfl fun i _ => real_cast (permanent_nonneg (block_psd hA i))

def twoLists (a : ℕ) : Fin a ⊕ Fin a ≃ Fin 2 × Fin a where
  toFun := Sum.elim (Prod.mk 0) (Prod.mk 1)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv z := by cases z <;> simp
  right_inv := by
    rintro ⟨i,r⟩
    fin_cases i <;> simp

/-- Lieb's two-block comparison, in the notation of (1.2). -/
theorem signed_two [NeZero a] {A : Pack a 2} (hA : A.PosSemidef) :
    (prices A permanent).permanent ≤ A.permanent := by
  have h := cut_with_cross hA (Prod.mk (0 : Fin 2)) (Prod.mk (1 : Fin 2))
  rw [mixed_eq, mixed_eq, mixed_eq, mixed_eq] at h
  rw [perm_two]
  exact h.trans (mixed_self A (twoLists a)).le

theorem signed_two_abs [NeZero a] {A : Pack a 2} (hA : A.PosSemidef) :
    ((prices A (fun C => ‖C.permanent‖)).permanent : ℂ) ≤ A.permanent := by
  refine le_trans (le_of_eq ?_) (signed_two hA)
  let M := prices A permanent
  change ((modulus M).permanent : ℂ) = M.permanent
  exact two_modulus_diag (signed_kernel_psd hA)

theorem signed_one (A : Pack a 1) :
    (prices A permanent).permanent = A.permanent := by
  rw [permanent_eq_elem_of_subsingleton _ 0]
  exact single_packet A

end Lieb
