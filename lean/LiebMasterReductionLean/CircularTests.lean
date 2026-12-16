module

public import LiebMasterReductionLean.CommonTrial
public import LiebMasterReductionLean.LogMeanSum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fock
open Tilt _root_.Lieb.Affine MeasureTheory Marginal
open Panels Real
variable {d : ℕ} {K : Type} {f g : Weight d}

/-- Positive sums of squared products and the regularized radial
factors satisfy the same circular comparison and an integrable majorant. -/
structure Test (f : Weight d) : Prop where
  cont : Continuous f
  nn : ∀ z, 0 ≤ f z
  majorant : ∃ g, Cone d g ∧ ∀ z, f z ≤ g z
  circle : ∀ v z, LogMean (fun w => f (changeCoord v z w))

theorem Cone.circle (hf : Cone d f) (v z : Fin d → ℂ) :
    LogMean (fun w => f (changeCoord v z w)) := by
  induction hf with
  | atom X =>
    apply LogMean.prod _ (fun i w => ‖proj (fun k => X k i) (changeCoord v z w)‖^2)
    exact fun _ _ => raw_mean (proj_analytic _ _ _)
  | add _ _ ih ig => exact ih.add ig
  | scale hc _ ih => exact (LogMean.constant hc).mul ih

theorem Cone.test (hf : Cone d f) : Test f :=
  ⟨hf.continuous,hf.nn,⟨f,hf,fun _ => le_rfl⟩,hf.circle⟩

namespace Test

theorem mean (hf : Test f) : Mean f (expected f) := by
  obtain ⟨g,hg,he⟩ := hf.majorant
  refine ⟨hg.mean.integrable.mono' (hf.cont.mul gaussian_cont).aestronglyMeasurable ?_,rfl⟩
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nn z) (gaussian_pos z).le)]
  exact mul_le_mul_of_nonneg_right (he z) (gaussian_pos z).le

theorem mul (hf : Test f) (hg : Test g) : Test (f*g) := by
  obtain ⟨u,hu,he⟩ := hf.majorant
  obtain ⟨v,hv,ha⟩ := hg.majorant
  exact ⟨hf.cont.mul hg.cont,fun z => mul_nonneg (hf.nn z) (hg.nn z),
    ⟨u*v,hu.mul hv,fun z => mul_le_mul (he z) (ha z) (hg.nn z) (hu.nn z)⟩,
    fun p z => (hf.circle p z).mul (hg.circle p z)⟩

theorem constant {c : ℝ} (hc : 0 ≤ c) : Test (d:=d) (fun _ => c) :=
  (Cone.constant hc).test

theorem radial (v : Fin d → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    Test (fun z => U x (‖proj v z‖^2)) := by
  refine ⟨(U_cont hx).comp (proj_cont v |>.norm.pow 2),fun _ => (U_pos hx _).le,?_,
    fun u z => U_mean_circle (proj_analytic _ u z) hx⟩
  refine ⟨_,Cone.scale (exp_pos 1).le (Cone.one.add (Cone.linear v)),fun z => ?_⟩
  exact (U_bound hx).trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left zero_le_one))
      (exp_pos _).le)

end Test

end Fock
end Lieb
