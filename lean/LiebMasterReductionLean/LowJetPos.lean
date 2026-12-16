module

public import LiebMasterReductionLean.LowJetBound

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace Jet
variable {v : Fin d → ℂ}

variable {a b : Jet}

theorem valid_simple (x y : ℂ) : (simple x y).Valid 0 := by
  refine ⟨sq_nonneg _,sq_nonneg _,?_⟩
  simp only [simple,norm_mul,mul_pow,norm_star,sub_zero]
  rw [mul_comm]

theorem valid_plus (ha : a.Valid 0) (hb : b.Valid 0) : (a.plus b).Valid 0 := by
  have hx := ha.2.2
  have hy := hb.2.2
  rw [sub_zero] at hx hy
  have h₁ := mul_nonneg ha.1 hb.2.1
  have h₂ := mul_nonneg hb.1 ha.2.1
  have h₃ : 2 * ‖a.slope‖ * ‖b.slope‖ ≤ a.val*b.cost+b.val*a.cost := by
    apply le_of_sq_le_sq _ (add_nonneg h₁ h₂)
    have h₄ := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha.1 ha.2.1)
    nlinarith only [h₄,sq_nonneg (a.val*b.cost-b.val*a.cost)]
  have h₅ := Complex.re_le_norm (a.slope * star b.slope)
  rw [norm_mul,norm_star] at h₅
  refine ⟨add_nonneg ha.1 hb.1,add_nonneg ha.2.1 hb.2.1,?_⟩
  rw [plus,cross_norm]
  linarith only [hx,hy,h₃,h₅]

theorem valid_times (ha : a.Valid 0) {t : ℝ} (ht : 0 ≤ t) : (a.times t).Valid 0 := by
  refine ⟨mul_nonneg ht ha.1,mul_nonneg ht ha.2.1,?_⟩
  rw [times,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg ht]
  linear_combination mul_le_mul_of_nonneg_left ha.2.2 (sq_nonneg t)

theorem From.valid {f : Field d} (hf : From v f) (z : Fin d → ℂ) : (f z).Valid 0 := by
  induction hf with
  | atom Y => exact valid_simple _ _
  | add _ _ hi hj => exact valid_plus hi hj
  | scale ht _ ih => exact valid_times ih ht

theorem realize (v : Fin d → ℂ) {H : Weight d} (hh : Cone d H) :
    ∃ f : Field d, From v f ∧ base f = H := by
  induction hh with
  | atom Y => exact ⟨_,From.atom Y,source_val _ _⟩
  | add _ _ hi hj =>
    obtain ⟨f,hf,rfl⟩ := hi
    obtain ⟨g,hg,rfl⟩ := hj
    exact ⟨_,hf.add hg,rfl⟩
  | scale ht _ ih =>
    obtain ⟨f,hf,rfl⟩ := ih
    exact ⟨_,hf.scale ht,rfl⟩

end Jet

end Low
end Lieb
