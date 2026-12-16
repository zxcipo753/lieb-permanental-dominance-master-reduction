module

public import LiebMasterReductionLean.CircularTests

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fock
open Tilt _root_.Lieb.Affine MeasureTheory Marginal
open Panels Real
variable {d : ℕ} {K : Type} {f g u v : Weight d}

structure RadialOrder (f g : Weight d) : Prop where
  low : Test f
  high : Test g
  test : ∀ h, Test h → expected (f*h) ≤ expected (g*h)

namespace RadialOrder

theorem refl (hf : Test f) : RadialOrder f f := ⟨hf,hf,fun _ _ => le_rfl⟩

theorem integral (h : RadialOrder f g) : expected f ≤ expected g := by
  simpa only [mul_one] using h.test 1 Cone.one.test

theorem mul (h₁ : RadialOrder f g) (h₂ : RadialOrder u v) : RadialOrder (f*u) (g*v) := by
  refine ⟨h₁.low.mul h₂.low,h₁.high.mul h₂.high,fun w hw => ?_⟩
  rw [mul_assoc]
  refine (h₁.test _ (h₂.low.mul hw)).trans ?_
  rw [mul_left_comm g u,mul_comm g v,mul_assoc]
  exact h₂.test _ (h₁.high.mul hw)

theorem scale (h : RadialOrder f g) {c : ℝ} (hc : 0 ≤ c) : RadialOrder (c • f) (c • g) :=
  (refl (Test.constant hc)).mul h

theorem prod (s : Finset K) {F G : K → Weight d} (h : ∀ i ∈ s, RadialOrder (F i) (G i)) :
    RadialOrder (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact refl Cone.one.test
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem regularize {v : Fin d → ℂ} (hv : square v = 1) {x : ℝ} (hx : 0 ≤ x) :
    RadialOrder (fun z => U x (‖proj v z‖^2)) (fun z => ‖proj v z‖^2) := by
  have h₁ := Test.radial v hx
  have h₂ := (Cone.linear v).test
  refine ⟨h₁,h₂,fun f hf => ?_⟩
  rw [mul_comm _ f,mul_comm _ f]
  exact replace_one hv hx f (hf.circle v) (hf.mul h₁).mean.integrable (hf.mul h₂).mean.integrable

end RadialOrder

/-- Polynomial comparisons are made first. Radial comparisons may
subsequently be made against the remaining factors, in any order. -/
def Replacement (f g : Weight d) := ∃ h, RadialOrder f h ∧ Below h g

namespace Replacement

theorem low (h : Replacement f g) : Test f := by
  obtain ⟨_,hh,_⟩ := h
  exact hh.low

theorem integral (h : Replacement f g) : expected f ≤ expected g := by
  obtain ⟨_,hh,he⟩ := h
  exact hh.integral.trans he.integral

theorem polynomial (h : Below f g) : Replacement f g :=
  ⟨f,RadialOrder.refl h.low.test,h⟩

theorem radial (h : RadialOrder f g) (hg : Cone d g) : Replacement f g :=
  ⟨g,h,Below.refl hg⟩

theorem prod (s : Finset K) {F G : K → Weight d} (h : ∀ i, Replacement (F i) (G i)) :
    Replacement (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  choose H h₁ h₂ using h
  exact ⟨∏ i ∈ s, H i, RadialOrder.prod s fun i _ => h₁ i, Below.prod s fun i _ => h₂ i⟩

end Replacement

end Fock
end Lieb
