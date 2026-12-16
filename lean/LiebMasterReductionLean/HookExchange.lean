module

public import LiebMasterReductionLean.HookBorder

/-!
# Mixed permanents and the exchange kernel

The contraction of the bordered determinant gap with the permanent
cofactor kernel on the complement is nonnegative.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Hook

variable {I : Type} [DecidableEq I] {s t : Finset I} {n : ℕ} {A : Matrix I I ℂ}

def cross (A : Matrix I I ℂ) (s t : Finset I) :=
  mixed A (Subtype.val : ↥s → I) (Subtype.val : ↥t → I)

omit [DecidableEq I] in
theorem cross_fin (A : Matrix I I ℂ) (e : Fin n ≃ ↥s) (f : Fin n ≃ ↥t) :
    cross A s t = (A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ f)).permanent := by
  rw [cross,← mixed_reindex _ _ _ e f,mixed_eq]

theorem cross_diag (A : Matrix I I ℂ) (s : Finset I) :
    cross A s s = (minor A s).permanent := mixed_eq ..

theorem cross_expand (A : Matrix I I ℂ) (e : Fin (n+1) ≃ ↥s) (f : Fin (n+1) ≃ ↥t)
    (r : Fin (n+1)) :
    cross A s t = ∑ j ∈ t, A (e r).val j * cross A (s.erase (e r).val) (t.erase j) := by
  rw [cross_fin A (r.cycleRange.symm.trans e) f,perm_row_zero,
    Finset.sum_subtype _ (p := fun j => j ∈ t) (fun _ => Iff.rfl),← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cross_fin A (removed e r) (removed f j)]
  simp only [submatrix_apply,Function.comp_apply,trans_apply,Fin.cycleRange_symm_zero]
  congr 2
  ext
  simp [removed]

theorem cross_row (A : Matrix I I ℂ) {i : I} (hi : i ∈ s) (hc : s.card = t.card) :
    cross A s t = ∑ j ∈ t, A i j * cross A (s.erase i) (t.erase j) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hm)).symm
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans (hc.symm.trans hm))).symm
  obtain ⟨r,hr⟩ := e.surjective ⟨i,hi⟩
  simpa only [hr] using cross_expand A e f r

theorem cross_psd (hp : A.PosSemidef) (s : Finset I) :
    (Matrix.of fun i j : ↥s => cross A (s.erase i.val) (s.erase j.val)).PosSemidef := by
  let e (i : ↥s) : Fin (s.card-1) ≃ ↥(s.erase i.val) :=
    (Fintype.equivFinOfCardEq (by simp [card_erase_of_mem i.property])).symm
  simp_rw [fun i j : ↥s => cross_fin A (e i) (e j)]
  exact permanent_kernel_psd hp _

variable [Fintype I]

def charge (A : Matrix I I ℂ) (s : Finset I) :=
  ∑ i ∈ sᶜ, ∑ j ∈ sᶜ, exchange A s i j * cross A ((sᶜ : Finset I).erase i) ((sᶜ : Finset I).erase j)

theorem charge_nonneg (hp : A.PosSemidef) (s : Finset I) : 0 ≤ charge A s := by
  have hm := ((exchange_psd hp s).submatrix (Subtype.val : ↥(sᶜ : Finset I) → I)).hadamard
    (cross_psd hp sᶜ)
  have hh := hm.dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct,mulVec,Pi.star_apply,star_one,mul_one,one_mul,hadamard_apply,
    submatrix_apply,of_apply] at hh
  simpa only [charge,← Finset.sum_attach sᶜ,Finset.attach_eq_univ] using hh

def pivot (A : Matrix I I ℂ) (s : Finset I) (i j : I) :=
  border A s i j * cross A ((sᶜ : Finset I).erase i) ((sᶜ : Finset I).erase j)

theorem charge_add (A : Matrix I I ℂ) (s : Finset I) :
    charge A s + (∑ i ∈ sᶜ, ∑ j ∈ sᶜ, pivot A s i j) = ((sᶜ : Finset I).card : ℂ) * value A s := by
  rw [charge,← sum_add_distrib]
  refine Eq.trans (b := ∑ _i ∈ sᶜ, value A s) (sum_congr rfl fun i hi => ?_) (by
    rw [sum_const,nsmul_eq_mul])
  rw [← sum_add_distrib,value,← cross_diag,cross_row A hi rfl,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [exchange,of_apply,pivot]
  ring

theorem charge_eq (A : Matrix I I ℂ) (s : Finset I) :
    charge A s = ∑ r ∈ s, ∑ i ∈ sᶜ, pivot A (s.erase r) i r := by
  simp only [charge,exchange_sum,sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hir : i ≠ r := fun he => mem_compl.mp hi (he.symm ▸ hr)
  have he : (s.erase r)ᶜ = insert r sᶜ := by ext; simp
  have h₁ : (insert r sᶜ : Finset I).erase i = insert r ((sᶜ : Finset I).erase i) := by
    rw [erase_insert_of_ne hir.symm]
  have h₂ : (insert r sᶜ : Finset I).erase r = sᶜ := erase_insert (by simpa using hr)
  rw [pivot,he,h₁,h₂,cross_row A (mem_insert_self r ((sᶜ : Finset I).erase i)) (by
    rw [card_insert_of_notMem (by simp [hr]),card_erase_of_mem hi]
    have := card_pos.mpr (show (sᶜ : Finset I).Nonempty from ⟨i,hi⟩)
    omega),erase_insert (by simp [hr]),mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

end Lieb.Reduction.Hook
