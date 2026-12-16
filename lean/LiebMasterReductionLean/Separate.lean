module

public import LiebMasterReductionLean.DirectSum
public import LiebMasterReductionLean.Reciprocal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
variable {I : Type} {b : ℕ}

def join : I ⊕ (Fin b × I) ≃ Fin (b+1) × I :=
  Equiv.ofBijective (Sum.elim (fun r => (0,r)) (fun p => (p.1.succ,p.2))) (by
    constructor
    · rintro (r|⟨i,r⟩) (s|⟨j,s⟩) <;> simp
      intro h; exact (Fin.succ_ne_zero _ h.symm).elim
    · rintro ⟨i,r⟩
      cases i using Fin.cases with
      | zero => exact ⟨.inl r,rfl⟩
      | succ i => exact ⟨.inr (i,r),rfl⟩)

def separate (C : Fin b → Matrix I I ℂ) := Matrix.of fun p q : Fin b × I =>
  if p.1 = q.1 then C p.1 p.2 q.2 else 0

theorem separate_eq (C : Fin (b+1) → Matrix I I ℂ) :
    (separate C).submatrix join join = Direct (C 0) (separate (fun i => C i.succ)) := by
  ext x y
  rcases x with r|⟨i,r⟩ <;> rcases y with s|⟨j,s⟩ <;>
    simp [separate,join,Direct]
  intro h; exact (Fin.succ_ne_zero _ h.symm).elim

variable [Fintype I] [DecidableEq I]

theorem separate_positive {C : Fin b → Matrix I I ℂ} (hp : ∀ i, (C i).PosSemidef) :
    (separate C).PosSemidef := by
  induction b with
  | zero =>
    have h : separate C = 1 := by ext i; exact Fin.elim0 i.1
    rw [h]
    exact PosSemidef.one
  | succ b ih =>
    have hh := direct_psd (hp 0) (ih (C:=fun i => C i.succ) (fun i => hp _))
    rw [← separate_eq] at hh
    have he := hh.submatrix join.symm
    simpa only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] using he

theorem separate_perm {C : Fin b → Matrix I I ℂ} (hp : ∀ i, (C i).PosSemidef) :
    (separate C).permanent = ∏ i, (C i).permanent := by
  induction b with
  | zero =>
    have h : separate C = 1 := by ext i; exact Fin.elim0 i.1
    simp [h]
  | succ b ih =>
    rw [← perm_reindex _ join,separate_eq,direct_permanent (hp 0)
      (separate_positive (fun i => hp i.succ)), Fin.prod_univ_succ,ih (fun i => hp i.succ)]

end Transfer
end Lieb
