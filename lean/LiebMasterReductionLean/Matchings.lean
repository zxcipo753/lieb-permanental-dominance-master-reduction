module

public import LiebMasterReductionLean.RotationMoment

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {K I : Type}

abbrev fibres (x : K → I) (k : I) := {i // x i = k}
abbrev Matches (x y : K → I) := {σ : Perm K // ∀ i, y (σ i) = x i}

def restrictMatch (x y : K → I) (σ : Matches x y) (k : I) :
    fibres x k ≃ fibres y k :=
  σ.val.subtypeEquiv (fun i => by rw [σ.property i])

def joinMatch (x y : K → I) (p : ∀ k, fibres x k ≃ fibres y k) : Matches x y where
  val := (sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight p).trans (sigmaFiberEquiv y))
  property i := (p (x i) ⟨i,rfl⟩).property

def matchEquiv (x y : K → I) : Matches x y ≃ (∀ k, fibres x k ≃ fibres y k) where
  toFun := restrictMatch x y
  invFun := joinMatch x y
  left_inv := by intro σ; apply Subtype.ext; ext i; rfl
  right_inv := by
    intro p
    funext k
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

omit [Fintype I] in
theorem count_fibre (x y : K → I) (k : I) :
    (∫ z, monomial (Fintype.card (fibres x k)) (Fintype.card (fibres y k)) z) =
      (Fintype.card (fibres x k ≃ fibres y k) : ℂ) := by
  rw [scalar_wick]
  split
  next he => rw [Fintype.card_equiv (Fintype.equivOfCardEq he)]
  next he =>
    have : IsEmpty (fibres x k ≃ fibres y k) :=
      ⟨fun e => he (Fintype.card_congr e)⟩
    simp

def word (x : K → I) (z : I → ℂ) := ∏ i, z (x i)

omit [DecidableEq K] in
theorem word_prod (x : K → I) (z : I → ℂ) :
    word x z = ∏ k, (z k) ^ Fintype.card (fibres x k) := by
  rw [word,← Fintype.prod_fiberwise' x z]
  simp only [Finset.prod_const,Finset.card_univ]

def paired (x y : K → I) (z : I → ℂ) :=
  word x z * star (word y z) * (gaussian z : ℂ)

omit [DecidableEq K] in
theorem paired_prod (x y : K → I) (z : I → ℂ) :
    paired x y z =
      ∏ k, monomial (Fintype.card (fibres x k)) (Fintype.card (fibres y k)) (z k) := by
  simp only [paired,word_prod,star_prod,star_pow,gaussian,Complex.ofReal_prod,
    monomial,Finset.prod_mul_distrib]

omit [DecidableEq K] in
theorem paired_integrable (x y : K → I) : Integrable (paired x y) := by
  rw [show paired x y = _ from funext (paired_prod x y)]
  exact Integrable.fintype_prod (μ := fun _ => volume) (f := fun k =>
    monomial (Fintype.card (fibres x k)) (Fintype.card (fibres y k))) (fun _ => monomial_integrable _ _)

theorem paired_integral (x y : K → I) :
    (∫ z, paired x y z) = (Fintype.card (Matches x y) : ℂ) := by
  rw [Fintype.card_congr (matchEquiv x y), Fintype.card_pi, Nat.cast_prod]
  simp_rw [paired_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun k =>
    monomial (Fintype.card (fibres x k)) (Fintype.card (fibres y k)))]
  exact Finset.prod_congr rfl fun k _ => count_fibre x y k

end Tilt
end Lieb
