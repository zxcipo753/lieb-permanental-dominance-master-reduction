module

public import LiebMasterReductionLean.Moments

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K]

def factor (v : K → I → ℂ) (x : K → ℝ) (s : Finset K) (i : K) (z : I → ℂ) :=
  if i ∈ s then U (x i) (‖proj (v i) z‖^2) else ‖proj (v i) z‖^2

def blend (v : K → I → ℂ) (x : K → ℝ) (s : Finset K) (z : I → ℂ) :=
  ∏ i, factor v x s i z

variable {v : K → I → ℂ} {x : K → ℝ}

theorem blend_integrable (hv : ∀ i, square (v i) = 1)
    (hx : ∀ i, 0 ≤ x i) (s : Finset K) :
    Integrable (fun z => blend v x s z * gaussian z) := by
  apply dominated_product v hv (factor v x s)
  · intro i
    have h := (proj_cont (v i)).norm.pow 2
    unfold factor
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi]
      exact (U_cont (hx i)).comp h
    simp only [ite_eq_right hi]
    exact h
  · intro i z
    unfold factor
    split
    · exact (U_pos (hx i) _).le
    · exact sq_nonneg _
  intro i z
  unfold factor
  split
  · exact U_bound (hx i)
  · exact (le_max_right _ _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr zero_le_one))

theorem blend_step (hv : ∀ i, square (v i) = 1)
    (hx : ∀ i, 0 ≤ x i) {s : Finset K} {i : K} (hi : i ∉ s) :
    (∫ z, blend v x (insert i s) z * gaussian z) ≤ ∫ z, blend v x s z * gaussian z := by
  let f := fun z => ∏ j ∈ Finset.univ.erase i, factor v x s j z
  have he (z) : blend v x s z = f z * ‖proj (v i) z‖^2 := by
    unfold blend f
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact congrArg (_ * ·) (ite_eq_right hi)
  have ht (z) : blend v x (insert i s) z = f z * U (x i) (‖proj (v i) z‖^2) := by
    unfold blend f
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun j hj => ?_)) ?_
    · simp only [factor, Finset.mem_insert,(Finset.mem_erase.mp hj).1,false_or]
    · simp [factor]
  simp_rw [ht,he]
  refine replace_one (hv i) (hx i) f ?_ ?_ ?_
  · intro z
    apply LogMean.prod _ (fun j w => factor v x s j (changeCoord (v i) z w))
    intro j _
    have h := proj_analytic (v j) (v i) z
    by_cases hj : j ∈ s
    · simp only [factor,ite_eq_left hj]
      exact U_mean_circle h (hx j)
    simp only [factor,ite_eq_right hj]
    exact raw_mean h
  · simp_rw [← ht]
    exact blend_integrable hv hx _
  · simp_rw [← he]
    exact blend_integrable hv hx _

theorem regularization (hv : ∀ i, square (v i) = 1) (hx : ∀ i, 0 ≤ x i) :
    (∫ z, (∏ i, U (x i) (‖proj (v i) z‖^2)) * gaussian z) ≤
      ∫ z, (∏ i, ‖proj (v i) z‖^2) * gaussian z := by
  have h (s : Finset K) : (∫ z, blend v x s z * gaussian z) ≤
      ∫ z, blend v x ∅ z * gaussian z := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | insert i s hi ih => exact (blend_step hv hx hi).trans ih
  simpa [blend,factor] using h Finset.univ

end Tilt
end Lieb
