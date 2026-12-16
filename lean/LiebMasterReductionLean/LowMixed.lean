module

public import LiebMasterReductionLean.LowCap

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]

def poly (Y : Matrix (Fin d) K ℂ) (z : Fin d → ℂ) := ∏ i, proj (fun k => Y k i) z

theorem mixed_expansion (Y Z : Matrix (Fin d) K ℂ) (σ : Perm K) :
    ∏ i, (Yᴴ * Z) i (σ i) =
      ∑ x : K → Fin d, coeff Y x * star (coeff Z (x ∘ σ.symm)) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.prod_sum,
    Finset.prod_mul_distrib,coeff,star_prod,star_star]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  exact Fintype.prod_equiv σ _ _ (fun i => by simp)

theorem mixed_weight (Y Z : Matrix (Fin d) K ℂ) (x : K → Fin d) :
    ∑ y : K → Fin d, coeff Y x * star (coeff Z y) * (Fintype.card (Matches x y) : ℂ) =
      ∑ σ : Perm K, coeff Y x * star (coeff Z (x ∘ σ.symm)) := by
  simp_rw [match_count_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => by simp [mul_ite]

def mixed (Y Z : Matrix (Fin d) K ℂ) (z : Fin d → ℂ) :=
  poly Y z * star (poly Z z) * (gaussian z : ℂ)

theorem mixed_expand (Y Z : Matrix (Fin d) K ℂ) (z : Fin d → ℂ) :
    mixed Y Z z = ∑ x : K → Fin d, ∑ y : K → Fin d,
      coeff Y x * star (coeff Z y) * Tilt.paired x y z := by
  rw [mixed,poly,poly,expand_forms,expand_forms,star_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [Tilt.paired,star_mul];ring

theorem mixed_wick (Y Z : Matrix (Fin d) K ℂ) :
    Integrable (mixed Y Z) ∧ (∫ z, mixed Y Z z) = (Yᴴ*Z).permanent := by
  have hi (x y : K → Fin d) :=
    (paired_integrable x y).const_mul (coeff Y x * star (coeff Z y))
  have hj (x : K → Fin d) := integrable_finsetSum Finset.univ fun y _ => hi x y
  have he : mixed Y Z = fun z => ∑ x, ∑ y, coeff Y x * star (coeff Z y) * Tilt.paired x y z :=
    funext (mixed_expand _ _)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun x _ => hj x),?_⟩
  rw [integral_finsetSum _ (fun x _ => hj x)]
  simp_rw [integral_finsetSum _ (fun _ _ => hi _ _),integral_const_mul,
    paired_integral,mixed_weight,perm_rows,mixed_expansion]
  rw [Finset.sum_comm]

end Low
end Lieb
