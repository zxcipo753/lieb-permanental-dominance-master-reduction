module

public import LiebMasterReductionLean.Gibbs

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

def deletePacket (A : Pack a (b+1)) (i : Fin (b+1)) : Pack a b :=
  let f := fun p : Fin b × Fin a => (i.succAbove p.1,p.2)
  A.submatrix f f

theorem delete_psd {A : Pack a (b+1)} (hA : A.PosSemidef) (i : Fin (b+1)) :
    (deletePacket A i).PosSemidef := hA.submatrix _

theorem value_delete (A : Pack a (b+1)) (i : Fin (b+1)) :
    packetValue A {i}ᶜ = (deletePacket A i).permanent.re := by
  let f : Fin b ≃ ↥({i}ᶜ : Finset (Fin (b+1))) :=
    (finSuccAboveEquiv i).trans (Equiv.subtypeEquivRight fun k => by simp)
  let e := f.prodCongr (Equiv.refl (Fin a))
  rw [packetValue, ← mixed_reindex A _ _ e e, mixed_eq]
  rfl

theorem delete_cut {A : Pack a (b+1)} (hA : A.PosSemidef) (i : Fin (b+1)) :
    packetP A i * (deletePacket A i).permanent.re ≤ A.permanent.re := by
  have h := value_union hA (disjoint_compl_right (a := ({i} : Finset (Fin (b+1)))))
  rwa [value_single, value_delete, Finset.union_compl, value_univ] at h

def quinticPrice (A : Pack 5 b) := movingMax A (allowance A)

theorem delete_price (A : Pack 5 (b+1)) (i : Fin (b+1)) :
    (quinticPrice A).submatrix i.succAbove i.succAbove = quinticPrice (deletePacket A i) := by
  ext j k
  simp only [quinticPrice, movingMax, replaceDiag, submatrix_apply, of_apply,
    Fin.succAbove_right_injective.eq_iff]
  rfl

theorem allowance_nonneg {A : Pack 5 b} (hA : A.PosSemidef) (i : Fin b) :
    0 ≤ allowance A i := (fifth_nonneg _).trans (fifth_allowance hA i)

theorem price_nonneg {A : Pack 5 b} (hA : A.PosSemidef) (i j : Fin b) :
    0 ≤ quinticPrice A i j := by
  change 0 ≤ if i = j then allowance A i else maxPD (block A i j)
  split
  · exact allowance_nonneg hA i
  exact (norm_nonneg _).trans (le_max_left _ _)

theorem price_diagonal (A : Pack 5 b) (i : Fin b) : quinticPrice A i i = allowance A i :=
  ite_eq_left rfl

theorem price_off (A : Pack 5 b) {i j : Fin b} (h : i ≠ j) :
    quinticPrice A i j = maxPD (block A i j) := ite_eq_right h

theorem row_vanish {A : Pack 5 b} (hA : A.PosSemidef) {i : Fin b} (h : packetP A i = 0) :
    (quinticPrice A).permanent = 0 := by
  have hz (j : Fin b) : quinticPrice A i j = 0 := by
    apply le_antisymm _ (price_nonneg hA i j)
    by_cases he : i = j
    · subst j
      rw [price_diagonal]
      exact (allowance_le_p hA i).trans_eq h
    rw [price_off A he]
    have ht := pd_edge hA i j
    rw [h, zero_mul] at ht
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) le_rfl (by simpa using ht)
  rw [perm_rows]
  exact Finset.sum_eq_zero fun g _ => Finset.prod_eq_zero (Finset.mem_univ i) (hz _)

theorem packets_positive_of_failure {A : Pack 5 b} (hA : A.PosSemidef)
    (hf : A.permanent.re < (quinticPrice A).permanent) : ∀ i, 0 < packetP A i := by
  intro i
  apply lt_of_le_of_ne (packetP_nonneg hA i)
  intro he
  rw [row_vanish hA he.symm] at hf
  exact hf.not_ge (Complex.nonneg_iff.mp (permanent_nonneg hA)).1

def ratio (A : Pack 5 b) (i : Fin b) := allowance A i / packetP A i

theorem fixed_probability {A : Pack 5 (b+1)} (hA : A.PosSemidef)
    (hf : A.permanent.re < (quinticPrice A).permanent) (i : Fin (b+1))
    (hi : (quinticPrice (deletePacket A i)).permanent ≤ (deletePacket A i).permanent.re) :
    Reveal.home (Reveal.gibbs (quinticPrice A)) i < ratio A i := by
  have hp := packets_positive_of_failure hA hf i
  have hz := lt_of_le_of_lt (Complex.nonneg_iff.mp (permanent_nonneg hA)).1 hf
  have hm : 0 < allowance A i := lt_of_lt_of_le (by positivity : 0 < 5 * packetP A i / 8)
    (le_max_right _ _)
  rw [Reveal.fixed_minor, price_diagonal, delete_price, ratio, div_lt_div_iff₀ hz hp]
  have hx := (mul_le_mul_of_nonneg_left hi hp.le).trans (delete_cut hA i)
  linarith only [mul_lt_mul_of_pos_left (hx.trans_lt hf) hm]

end Lieb
