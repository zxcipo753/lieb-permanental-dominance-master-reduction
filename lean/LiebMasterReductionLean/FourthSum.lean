module
public import LiebMasterReductionLean.FourthPaid

/-! Combine the covariance and matching estimates using the same
balanced edge rates in both directions. -/
@[expose] public section
noncomputable section
open Real Matrix Finset Lieb.Balance Lieb.SquareTerms
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Fourth

variable {n : ℕ} {A : Square n}

def weight (A : Square n) (x : Fin n → ℝ) (i j : Fin n) :=
  links A i j * (coefficient (x i)*coefficient (x j))

theorem balance (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, ∑ j, weight A x i j = load (x i)) ∧
      (∀ i j, 0 < links A i j → 0 < x i) ∧ ∑ i, gain (x i) ≤ log A.permanent.re := by
  have hn (i j) : 0 ≤ links A i j := ite_nonneg le_rfl (sq_nonneg _)
  have hs : (links A).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [links,of_apply,eq_comm (a:=j) (b:=i),← hp.isHermitian.apply i j,norm_star]
  obtain ⟨x,u,hx,hp',hf,_,he⟩ := scales_exist (B:=fun _ => 0) (H:=links A)
    (fun _ => le_rfl) hn hs
  refine ⟨x,hx,?_,?_,?_⟩
  · intro i
    have hh := congrFun hf i
    simp only [update,add_zero,one_mul] at hh
    have ht := coefficient_identity (hx i)
    simp only [weight,mul_left_comm (links A i _) (coefficient (x i)),← mul_sum]
    unfold load
    rw [show ∑ j, links A i j * coefficient (x j) = radius (x i)*coefficient (x i)
      by linarith only [hh,ht]]
    ring
  · intro i j hij
    by_contra! h
    have hh := hp' i
    rw [he i j hij,le_antisymm h (hx i),coefficient,zero_div] at hh
    exact lt_irrefl _ hh
  have hcov := covariance_of_tilt gaussian_tilt _ A hp hu (fun i => coefficient (x i))
    (fun i => coefficient_nonneg (hx i))
  have hfix (i : Fin n) : covarianceIncrement A (fun j => coefficient (x j)) i = x i := by
    refine Eq.trans ?_ (congrFun hf i)
    rw [covarianceIncrement,update,← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => links A i j * coefficient (x j)) (mem_univ i)]
    simp only [links,of_apply,hu,norm_one,one_pow,one_mul,add_zero,ite_true,zero_mul,zero_add]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (mem_erase.mp hj).1.symm]
  simp_rw [hfix,← Panels.cost_eq (hx _)] at hcov
  exact hcov

theorem charge (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    {x d a : Fin n → ℝ} (h : ∀ i, Node (x i) (d i) (a i))
    (hr : ∀ i, ∑ j, weight A x i j = load (x i))
    (he : ∀ i j, 0 < links A i j → 0 < x i) :
    (∑ i, ∑ j, links A i j ^ 2 * d i * d j) ≤
      ∑ i, a i * load (x i) + 1.12 * log A.permanent.re := by
  let w := weight A x
  let f := fun i j => 0.3465 * links A i j * w i j / (load (x i) + load (x j) - w i j)
  have hl (i j) : links A j i = links A i j := by
    simp only [links,of_apply,eq_comm (a:=j) (b:=i),← hp.isHermitian.apply i j,norm_star]
  have hn (i j) : 0 ≤ links A i j := ite_nonneg le_rfl (sq_nonneg _)
  have hw (i j) : 0 ≤ w i j := mul_nonneg (hn _ _)
    (mul_nonneg (coefficient_nonneg (h i).nn) (coefficient_nonneg (h j).nn))
  have hs (i j) : w j i = w i j := by unfold w weight; rw [hl i j,mul_comm (coefficient (x j))]
  have hh : ∑ i, ∑ j, f i j ≤ log A.permanent.re :=
    reward hp hu w hw hs (by simp [w,weight,links]) _ hr
  have hle (i j) : w i j ≤ load (x i) :=
    (single_le_sum (f:=w i) (fun _ _ => hw _ _) (mem_univ j)).trans_eq (hr i)
  have hpay (i j) : 2 * (links A i j ^ 2 * d i * d j) ≤
      a i*w i j + a j*w j i + 2.24 * f i j := by
    rw [hs i j]
    rcases (hn i j).eq_or_lt with hz|hz
    · simp [f,w,weight,← hz]
    have hi := he i j hz
    have hj := he j i ((hl i j).symm ▸ hz)
    have hedge : Edge (x i) (x j) (links A i j) :=
      ⟨hi,hj,hz,links_le hp hu i j,hle i j,(hs i j).symm.le.trans (hle j i)⟩
    have ht := mul_le_mul_of_nonneg_right (hedge.paid (h i) (h j)) (hw i j)
    have hu' := coefficient_pos hi
    have hv' := coefficient_pos hj
    have hden := hedge.den
    unfold f w weight
    unfold w weight at ht
    rw [show 2 * (links A i j ^ 2 * d i * d j) =
      2*links A i j*d i*d j/(coefficient (x i)*coefficient (x j)) *
        (links A i j*(coefficient (x i)*coefficient (x j))) by field_simp]
    refine ht.trans_eq ?_
    ring
  have hg := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => hpay i j))
  simp only [sum_add_distrib,← mul_sum] at hg
  rw [sum_comm (f:=fun i j => a j*w j i)] at hg
  change ∀ i, ∑ j, w i j = _ at hr
  simp_rw [← mul_sum,hr] at hg
  linarith only [hg,hh]

end Lieb.Reduction.Fourth
