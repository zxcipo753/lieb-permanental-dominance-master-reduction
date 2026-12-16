module

public import LiebMasterReductionLean.Matchings

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K] [DecidableEq K]

def coeff (Y : Matrix I K ℂ) (x : K → I) : ℂ := ∏ i, star (Y (x i) i)

theorem expand_forms (Y : Matrix I K ℂ) (z : I → ℂ) :
    ∏ i, proj (fun k => Y k i) z = ∑ x : K → I, coeff Y x * word x z := by
  simp only [proj,dotProduct,Pi.star_apply,Fintype.prod_sum,Finset.prod_mul_distrib,coeff,word]

theorem expand_gram (Y : Matrix I K ℂ) (σ : Perm K) :
    ∏ i, (Yᴴ * Y) i (σ i) =
      ∑ x : K → I, coeff Y x * star (coeff Y (x ∘ σ.symm)) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.prod_sum,
    Finset.prod_mul_distrib,coeff,star_prod,star_star]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  exact Fintype.prod_equiv σ _ _ (fun i => by simp)

variable [DecidableEq I]

omit [Fintype I] in
theorem match_count_sum (x y : K → I) :
    (Fintype.card (Matches x y) : ℂ) =
      ∑ σ : Perm K, if y = x ∘ σ.symm then (1:ℂ) else 0 := by
  have he (σ : Perm K) : (∀ i, y (σ i) = x i) ↔ y = x ∘ σ.symm := by
    constructor
    · intro h; funext i; simpa using h (σ.symm i)
    rintro rfl i
    simp
  unfold Matches
  rw [Fintype.card_subtype]
  simp only [he,Finset.sum_boole]

theorem match_weight (Y : Matrix I K ℂ) (x : K → I) :
    ∑ y : K → I, coeff Y x * star (coeff Y y) * (Fintype.card (Matches x y) : ℂ) =
      ∑ σ : Perm K, coeff Y x * star (coeff Y (x ∘ σ.symm)) := by
  simp_rw [match_count_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [mul_ite]

theorem match_permanent (Y : Matrix I K ℂ) :
    ∑ x : K → I, ∑ y : K → I,
      coeff Y x * star (coeff Y y) * (Fintype.card (Matches x y) : ℂ) =
        (Yᴴ * Y).permanent := by
  simp_rw [match_weight,perm_rows,expand_gram]
  rw [Finset.sum_comm]

end Tilt
end Lieb
