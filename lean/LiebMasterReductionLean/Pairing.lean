module

public import LiebMasterReductionLean.Edges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

/-- Intrinsic characterization of the subgroup used in the forward implication. -/
theorem mem_wreath [NeZero a] (g : Perm (Fin b × Fin a)) :
    g ∈ wreath a b ↔ ∀ x y, (g x).1 = (g y).1 ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨σ, τ, rfl⟩ x y
    exact σ.injective.eq_iff
  · intro h
    let s (i : Fin b) := (g (i, 0)).1
    let t (i : Fin b) (r : Fin a) := (g (i, r)).2
    have hs : Function.Injective s := fun i j => (h (i,0) (j,0)).mp
    have ht (i : Fin b) : Function.Injective (t i) := by
      intro r u he
      exact congrArg Prod.snd (g.injective
        (Prod.ext ((h (i,r) (i,u)).mpr rfl) he))
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs),
      fun i => Equiv.ofBijective (t i) (Finite.injective_iff_bijective.mp (ht i)), ?_⟩
    exact Perm.ext fun x => Prod.ext ((h x (x.1, 0)).mpr rfl) rfl

/-- The ordered labels 0,1 and 2,3 are the two fibres of this bijection. -/
def pairing : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

theorem pair_mem (g : Perm (Fin 4)) :
    g ∈ D8 ↔ pairing.symm.permCongr g ∈ wreath 2 2 := by
  have hdiv (x y : Fin 4) :
      (pairing.symm x).1 = (pairing.symm y).1 ↔ x.val / 2 = y.val / 2 := Fin.ext_iff
  rw [mem_wreath]
  constructor
  · intro h x y
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_symm, hdiv,
      h (pairing x) (pairing y), ← hdiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro h x y
    have hh := h (pairing.symm x) (pairing.symm y)
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, hdiv, hdiv] at hh
    exact hh

def pairEquiv : D8 ≃ wreath 2 2 := Equiv.subtypeEquiv pairing.symm.permCongr pair_mem

theorem card_D8 : Fintype.card D8 = 8 := by
  rw [Fintype.card_congr pairEquiv, ← Fintype.card_congr (wreathEquiv (a:=2) (b:=2))]
  simp [Fintype.card_perm]

def paired (A : Square 4) : Pack 2 2 := A.submatrix pairing pairing

theorem term_reindex {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix J J ℂ) (e : I ≃ J) (g : Perm J) :
    term (A.submatrix e e) (e.symm.permCongr g) = term A g := by
  unfold term
  rw [← Equiv.prod_comp e (fun i => A i (g i))]
  simp

theorem pair_signed (C : Square 4) :
    pairSum C = (prices (paired C) permanent).permanent := by
  rw [← signed_expansion, ← Equiv.sum_comp pairEquiv (fun g => term (paired C) g.val)]
  exact Finset.sum_congr rfl fun g _ => (term_reindex C pairing g.val).symm

theorem abs_expansion [NeZero a] (A : Pack a b) :
    ∑ g : wreath a b, ‖term A g.val‖ =
    (prices A (fun C => (modulus C).permanent)).permanent := by
  rw [← Equiv.sum_comp (wreathEquiv (a := a) (b := b)) (fun g => ‖term A g.val‖),
    Fintype.sum_prod_type, perm_rows]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∑ τ : Fin b → Perm (Fin a), ‖∏ x, A x (prodShear σ τ x)‖) =
    ∏ i, (modulus (block A i (σ i))).permanent
  simp_rw [perm_rows, norm_prod]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun τ _ => Fintype.prod_prod_type _

theorem pair_unsigned (C : Square 4) :
    pairAbs C = (prices (paired C) (fun B => (modulus B).permanent)).permanent := by
  rw [← abs_expansion, ← Equiv.sum_comp pairEquiv (fun g => ‖term (paired C) g.val‖)]
  exact Finset.sum_congr rfl fun g _ => congrArg (‖·‖) (term_reindex C pairing g.val).symm

theorem perm_two {R : Type} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [permanent, ← Equiv.sum_comp Perm.decomposeFin'.symm (fun g => ∏ r, A (g r) r),
    Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ,
    Perm.decomposeFin'_symm, Perm.decomposeFin'Symm_zero, Perm.decomposeFin'Symm_succ]
  simp [Fin.succAbove]
  ring

end Lieb
