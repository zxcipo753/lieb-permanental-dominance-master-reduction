module

public import LiebMasterReductionLean.RootCone

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fock
open Tilt _root_.Lieb.Affine MeasureTheory Marginal
variable {d n : ℕ} {f g h : Weight d} {K : Type}

/-- Testing on products of linear forms suffices for replacement in any
product of sums of squares used below. -/
structure Below (f g : Weight d) : Prop where
  low : Cone d f
  high : Cone d g
  test : ∀ h, Cone d h → expected (f*h) ≤ expected (g*h)

theorem expected_add (hf : Cone d f) (hg : Cone d g) :
    expected (f+g) = expected f + expected g := (hf.mean.add hg.mean).value

theorem expected_scale (hf : Cone d f) (c : ℝ) :
    expected (c • f) = c * expected f := (hf.mean.mul c).value

namespace Below

theorem of_roots (hf : Cone d f) (hg : Cone d g)
    (h : ∀ (n : ℕ) (Y : Matrix (Fin d) (Fin n) ℂ),
      expected (f * roots Y) ≤ expected (g * roots Y)) : Below f g := by
  refine ⟨hf,hg,fun u hu => ?_⟩
  induction hu with
  | atom X => exact h _ X
  | add h₁ h₂ ih₁ ih₂ =>
    rw [mul_add,mul_add,expected_add (hf.mul h₁) (hf.mul h₂),
      expected_add (hg.mul h₁) (hg.mul h₂)]
    exact add_le_add ih₁ ih₂
  | scale hc hu ih =>
    rw [mul_smul_comm,mul_smul_comm,expected_scale (hf.mul hu),expected_scale (hg.mul hu)]
    exact mul_le_mul_of_nonneg_left ih hc

theorem refl (hf : Cone d f) : Below f f := ⟨hf,hf,fun _ _ => le_rfl⟩

theorem trans (h₁ : Below f g) (h₂ : Below g h) : Below f h :=
  ⟨h₁.low,h₂.high,fun u hu => (h₁.test u hu).trans (h₂.test u hu)⟩

theorem integral (h : Below f g) : expected f ≤ expected g := by
  simpa only [mul_one] using h.test 1 Cone.one

theorem mul {u v : Weight d} (h₁ : Below f g) (h₂ : Below u v) : Below (f*u) (g*v) := by
  refine ⟨h₁.low.mul h₂.low,h₁.high.mul h₂.high,fun w hw => ?_⟩
  rw [mul_assoc]
  refine (h₁.test _ (h₂.low.mul hw)).trans ?_
  rw [mul_left_comm g u,mul_comm g v,mul_assoc]
  exact h₂.test _ (h₁.high.mul hw)

theorem scale (h : Below f g) {c : ℝ} (hc : 0 ≤ c) : Below (c • f) (c • g) := by
  refine ⟨Cone.scale hc h.low,Cone.scale hc h.high,fun w hw => ?_⟩
  rw [smul_mul_assoc,smul_mul_assoc,expected_scale (h.low.mul hw),expected_scale (h.high.mul hw)]
  exact mul_le_mul_of_nonneg_left (h.test _ hw) hc

theorem add {u v : Weight d} (h₁ : Below f g) (h₂ : Below u v) : Below (f+u) (g+v) := by
  refine ⟨h₁.low.add h₂.low,h₁.high.add h₂.high,fun w hw => ?_⟩
  rw [add_mul,add_mul,expected_add (h₁.low.mul hw) (h₂.low.mul hw),
    expected_add (h₁.high.mul hw) (h₂.high.mul hw)]
  exact add_le_add (h₁.test _ hw) (h₂.test _ hw)

theorem prod (s : Finset K) {F G : K → Weight d} (h : ∀ i ∈ s, Below (F i) (G i)) :
    Below (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact refl Cone.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Below

theorem mean_join {m : ℕ} (X : ArrayM d m) (Y : ArrayM d n) :
    (Xᴴ * X).permanent.re * (Yᴴ * Y).permanent.re + (density X * density Y).trace.re ≤
      expected (roots X * roots Y) := by
  rw [← roots_join,show expected (roots (X.fromCols Y)) = _ from (roots_mean (X.fromCols Y)).value]
  have h := Complex.re_le_re (density_cut X Y)
  rw [Complex.add_re,Complex.mul_re,
    ← (Complex.nonneg_iff.mp (permanent_nonneg (posSemidef_conjTranspose_mul_self X))).2,
    zero_mul,sub_zero] at h
  exact h

end Fock
end Lieb
