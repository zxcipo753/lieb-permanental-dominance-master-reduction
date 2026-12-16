module

public import LiebMasterReductionLean.QuadraticMean
public import LiebMasterReductionLean.UnequalExchange

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fock
open Tilt _root_.Lieb.Affine MeasureTheory
variable {d n : ℕ} {K J : Type} [Fintype K] [Fintype J]

abbrev Weight (d : ℕ) := (Fin d → ℂ) → ℝ

def roots (Y : Matrix (Fin d) K ℂ) : Weight d :=
  fun z => ∏ i, ‖proj (fun k => Y k i) z‖^2

theorem roots_join (X : Matrix (Fin d) K ℂ) (Y : Matrix (Fin d) J ℂ) :
    roots (X.fromCols Y) = roots X * roots Y := by
  funext z
  rw [roots,Fintype.prod_sum_type]
  rfl

theorem roots_reindex (X : Matrix (Fin d) K ℂ) (e : J ≃ K) :
    roots (X.submatrix id e) = roots X := by
  funext z
  exact e.prod_comp fun i => ‖proj (fun k => X k i) z‖^2

theorem roots_mean [DecidableEq K] (X : Matrix (Fin d) K ℂ) :
    Mean (roots X) (Xᴴ * X).permanent.re := Mean.wick_mean X

/-- Finite nonnegative combinations of squared products of linear forms.
The empty product is allowed and different summands may have different degrees. -/
inductive Cone (d : ℕ) : Weight d → Prop where
  | atom {n : ℕ} (Y : Matrix (Fin d) (Fin n) ℂ) : Cone d (roots Y)
  | add {f g} : Cone d f → Cone d g → Cone d (f+g)
  | scale {c : ℝ} {f} : 0 ≤ c → Cone d f → Cone d (c • f)

namespace Cone
variable {f g : Weight d}

theorem of_roots (X : Matrix (Fin d) K ℂ) : Cone d (roots X) := by
  rw [← roots_reindex X (Fintype.equivFin K).symm]
  exact atom _

theorem one : Cone d 1 := by
  let X : Matrix (Fin d) (Fin 0) ℂ := 0
  have h : roots X = 1 := by ext; simp [roots]
  exact h ▸ atom X

theorem constant {c : ℝ} (hc : 0 ≤ c) : Cone d (fun _ => c) := by
  have h : (c • (1 : Weight d)) = fun _ => c := by ext; simp
  exact h ▸ scale hc one

theorem linear (v : Fin d → ℂ) : Cone d (fun z => ‖proj v z‖^2) := by
  let X := Matrix.of (fun i (_ : Fin 1) => v i)
  have h : roots X = fun z => ‖proj v z‖^2 := by ext; simp [roots,X]
  exact h ▸ atom X

theorem mean (hf : Cone d f) : Mean f (expected f) := by
  refine ⟨?_,rfl⟩
  induction hf with
  | atom X => exact (roots_mean X).integrable
  | add _ _ ih ig =>
    simp only [Pi.add_apply,add_mul]
    exact ih.add ig
  | scale h _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact ih.const_mul _

theorem continuous (hf : Cone d f) : Continuous f := by
  induction hf with
  | atom X => exact continuous_finsetProd _ fun _ _ => (proj_cont _).norm.pow 2
  | add _ _ ih ig => exact ih.add ig
  | scale h _ ih => exact continuous_const.smul ih

theorem nn (hf : Cone d f) (z : Fin d → ℂ) : 0 ≤ f z := by
  induction hf with
  | atom X => exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  | add _ _ ih ig => exact add_nonneg ih ig
  | scale h _ ih => exact mul_nonneg h ih

theorem mul_atom (hf : Cone d f) (Y : Matrix (Fin d) (Fin n) ℂ) : Cone d (f * roots Y) := by
  induction hf with
  | atom X => rw [← roots_join]; exact of_roots _
  | add _ _ ih ig => rw [add_mul]; exact ih.add ig
  | scale h _ ih => rw [smul_mul_assoc]; exact scale h ih

theorem mul (hf : Cone d f) (hg : Cone d g) : Cone d (f*g) := by
  induction hg with
  | atom X => exact hf.mul_atom X
  | add _ _ ih ig => rw [mul_add]; exact ih.add ig
  | scale h _ ih => rw [mul_smul_comm]; exact scale h ih

omit [Fintype K] in
theorem sum (s : Finset K) (F : K → Weight d) (h : ∀ i ∈ s, Cone d (F i)) :
    Cone d (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact constant le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

omit [Fintype K] in
theorem prod (s : Finset K) (F : K → Weight d) (h : ∀ i ∈ s, Cone d (F i)) :
    Cone d (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Cone

end Fock
end Lieb
