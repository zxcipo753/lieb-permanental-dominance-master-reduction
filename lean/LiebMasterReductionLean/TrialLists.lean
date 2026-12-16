module

public import LiebMasterReductionLean.Separate
public import LiebMasterReductionLean.CosetKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
variable {a b d : ℕ} {J : Type}

abbrev Letters (a b : ℕ) (J : Type) := (Fin b × Fin a) ⊕ J
abbrev Space (a b : ℕ) (J : Type) := (Fin b × (Fin 2 × Fin a)) ⊕ J

def path (s : Fin 2) (τ : Word a b) (o : Perm J) : Letters a b J → Space a b J :=
  Sum.elim (fun p => .inl (p.1,(s,τ p.1 p.2))) (fun j => .inr (o j))

def trialGram (B : Fin b → Pack a 2) (E : Matrix J J ℂ) := Direct (separate B) E

theorem path_matrix (B : Fin b → Pack a 2) (E : Matrix J J ℂ)
    (s : Fin 2) (τ : Word a b) (o : Perm J) :
    (trialGram B E).submatrix (path s τ o) (path s τ o) =
      Direct (separate (fun i => (block (B i) s s).submatrix (τ i) (τ i))) (E.submatrix o o) := by
  ext x y
  rcases x with ⟨i,r⟩|r <;> rcases y with ⟨j,t⟩|t <;>
    simp [trialGram,path,separate,Direct,block]
  split
  next h => subst j; rfl
  rfl

variable [Fintype J] [DecidableEq J]

theorem path_perm {B : Fin b → Pack a 2} {E : Matrix J J ℂ}
    (hb : ∀ i, (B i).PosSemidef) (he : E.PosSemidef)
    (s : Fin 2) (τ : Word a b) (o : Perm J) :
    ((trialGram B E).submatrix (path s τ o) (path s τ o)).permanent.re =
      (∏ i, packetP (B i) s) * E.permanent.re := by
  have hx (i) := (block_psd (hb i) s).submatrix (τ i)
  rw [path_matrix,direct_permanent (separate_positive hx) (he.submatrix o),
    separate_perm hx,perm_reindex E o]
  simp_rw [perm_reindex _ (τ _)]
  have hi (i) : (block (B i) s s).permanent = (packetP (B i) s : ℂ) :=
    (real_cast (permanent_nonneg (block_psd (hb i) s))).symm
  simp_rw [hi,← Complex.ofReal_prod,Complex.re_ofReal_mul]

omit [DecidableEq J] in
theorem path_term (C : Joint a b J) (B : Fin b → Pack a 2)
    (σ : Perm (Fin b)) (τ κ : Word a b) (o l : Perm J)
    (hx : ∀ i, block (B i) 0 1 = block (orbitGram C) i (σ i)) :
    term ((trialGram B (sideGram C)).submatrix (path 0 1 1) (path 1 τ o))
        (Equiv.sumCongr (Equiv.prodShear 1 κ) l) =
      term C ((Equiv.sumCongr (Equiv.prodShear σ τ) o) *
        (Equiv.sumCongr (Equiv.prodShear 1 κ) l)) := by
  apply Finset.prod_congr rfl
  rintro (⟨i,r⟩|j) _
  · change separate B (i, (0,r)) (i, (1,τ i (κ i r))) =
      block (orbitGram C) i (σ i) r (τ i (κ i r))
    rw [← hx,separate,of_apply,ite_eq_left rfl]
    rfl
  · rfl

end Transfer
end Lieb
