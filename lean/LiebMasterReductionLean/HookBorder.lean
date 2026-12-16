module

public import LiebMasterReductionLean.HookBound

/-!
# Bordered principal determinants and row exchange
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Hook
open Lieb.Reduction.Minors

variable {I : Type} [DecidableEq I] {s : Finset I} {n : ℕ}

def slot (s : Finset I) (i : I) : Option ↥s → I
  | none => i
  | some j => j.val

def border (A : Matrix I I ℂ) (s : Finset I) (i j : I) :=
  (A.submatrix (slot s i) (slot s j)).det

theorem border_fin (A : Matrix I I ℂ) (e : Fin n ≃ ↥s) (i j : I) :
    border A s i j =
      (A.submatrix (addSlot (Subtype.val ∘ e) i) (addSlot (Subtype.val ∘ e) j)).det := by
  let u := (finSuccEquiv n).trans (optionCongr e)
  have he (r : I) : slot s r ∘ u = addSlot (Subtype.val ∘ e) r := by
    funext k
    cases k using Fin.cases <;> simp [u,slot]
  rw [border,← det_submatrix_equiv_self u,submatrix_submatrix,he,he]

theorem border_self (A : Matrix I I ℂ) {i : I} (hi : i ∉ s) :
    border A s i i = (minor A (insert i s)).det := by
  let f : Option ↥s → ↥(insert i s)
    | none => ⟨i,mem_insert_self ..⟩
    | some j => ⟨j,mem_insert_of_mem j.property⟩
  have hf : Function.Injective f := by
    rintro (_|j) (_|k) h
    · rfl
    · have he : i = k.val := congrArg (fun z : ↥(insert i s) => z.val) h
      exact (hi (he.symm ▸ k.property)).elim
    · have he : j.val = i := congrArg (fun z : ↥(insert i s) => z.val) h
      exact (hi (he ▸ j.property)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun z : ↥(insert i s) => z.val) h))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simp [hi]⟩)
  have he : Subtype.val ∘ e = slot s i := by funext k; cases k <;> rfl
  rw [← det_submatrix_equiv_self e,minor,submatrix_submatrix,he,border]

def exchange (A : Matrix I I ℂ) (s : Finset I) : Matrix I I ℂ :=
  Matrix.of fun i j => A i j * (minor A s).det - border A s i j

theorem exchange_fin (A : Matrix I I ℂ) (e : Fin n ≃ ↥s) :
    exchange A s = gap A (Subtype.val ∘ e) := by
  ext i j
  simp only [exchange,of_apply,gap,border_fin A e,minor]
  rw [← det_submatrix_equiv_self e,submatrix_submatrix]

theorem exchange_psd {A : Matrix I I ℂ} (hp : A.PosSemidef) (s : Finset I) :
    (exchange A s).PosSemidef := by
  rw [exchange_fin A (Fintype.equivFin ↥s).symm]
  exact gap_psd hp _

def removed (e : Fin (n+1) ≃ ↥s) (r : Fin (n+1)) :
    Fin n ≃ ↥(s.erase (e r).val) :=
  let f : Fin n → ↥(s.erase (e r).val) := fun k =>
    ⟨(e (r.succAbove k)).val,mem_erase.mpr ⟨fun he =>
      Fin.succAbove_ne r k (e.injective (Subtype.ext he)),(e _).property⟩⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ he => (Fin.succAbove_right_injective (p := r)) (e.injective
      (Subtype.ext (congrArg (fun z : ↥(s.erase (e r).val) => z.val) he))),by
        have h := Fintype.card_congr e
        simp only [Fintype.card_fin,Fintype.card_coe] at h
        simp [card_erase_of_mem (e r).property,← h]⟩)

theorem border_minor (A : Matrix I I ℂ) (e : Fin (n+1) ≃ ↥s) (i : I) (r : Fin (n+1)) :
    let f := Subtype.val ∘ e
    let B := A.submatrix (addSlot f i) (addSlot f i)
    border A (s.erase (e r).val) i (e r).val =
      (-1:ℂ)^r.val * (B.submatrix r.succ.succAbove Fin.succ).det := by
  intro f B
  let M := B.submatrix r.succ.succAbove Fin.succ
  have he : M.submatrix id r.cycleRange.symm =
      A.submatrix (addSlot (Subtype.val ∘ removed e r) i)
        (addSlot (Subtype.val ∘ removed e r) (e r).val) := by
    ext x y
    cases x using Fin.cases <;> cases y using Fin.cases <;>
      simp [M,B,f,Fin.cycleRange_symm_zero,Fin.cycleRange_symm_succ,removed]
  rw [border_fin A (removed e r),← he,det_permute']
  simp [Fin.sign_cycleRange,M]

theorem exchange_sum (A : Matrix I I ℂ) (s : Finset I) (i j : I) :
    exchange A s i j = ∑ r ∈ s, border A (s.erase r) i r * A r j := by
  suffices ∀ n, (Fin n ≃ ↥s) → exchange A s i j =
      ∑ r ∈ s, border A (s.erase r) i r * A r j from
    this _ (Fintype.equivFin ↥s).symm
  rintro (_|n) e
  · rw [exchange_fin A e]
    have hs := Fintype.card_congr e
    simp at hs
    have hs' := Finset.card_eq_zero.mp hs.symm
    subst s
    simp [gap,det_isEmpty]
  let f := Subtype.val ∘ e
  let B := A.submatrix (addSlot f i) (addSlot f j)
  have hb : B.submatrix Fin.succ Fin.succ = A.submatrix f f := by ext; simp [B]
  rw [exchange_fin A e,gap,of_apply]
  change A i j * _ - B.det = _
  rw [det_succ_column_zero B,Fin.sum_univ_succ,Fin.succAbove_zero,hb]
  rw [show B 0 0 = A i j from rfl,Fin.val_zero,pow_zero,one_mul,sub_add_cancel_left,
    ← Finset.sum_neg_distrib,Finset.sum_subtype _ (p := fun i => i ∈ s) (fun _ => Iff.rfl),
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm : B.submatrix r.succ.succAbove Fin.succ =
      (A.submatrix (addSlot f i) (addSlot f i)).submatrix r.succ.succAbove Fin.succ := by
    ext; simp [B]
  rw [border_minor A e,hm,show B r.succ 0 = A (e r).val j by simp [B,f],Fin.val_succ,pow_succ]
  change _ = (-1:ℂ)^r.val * _ * _
  ring

end Lieb.Reduction.Hook
