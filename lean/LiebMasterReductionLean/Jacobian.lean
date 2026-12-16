module

public import LiebMasterReductionLean.Product

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

theorem linear_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L T : E →ₗ[ℝ] E) (h : ∀ z, T (L z) = z)
    {f : E → ℝ} (hc : Continuous f) (hi : Integrable f) :
    Integrable (fun z => f (L z)) ∧
      (∫ z, f (L z)) = |(LinearMap.det L)⁻¹| * ∫ z, f z := by
  have hd := congrArg LinearMap.det (show T.comp L = LinearMap.id from LinearMap.ext h)
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have hn := right_ne_zero_of_mul_eq_one hd
  have hm := L.continuous_of_finiteDimensional.aemeasurable (μ := volume)
  have hg := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn
  constructor
  · apply (integrable_map_measure hc.aestronglyMeasurable hm).mp
    rw [hg,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top]
    exact hi
  rw [← integral_map hm hc.aestronglyMeasurable,hg,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]

def stretch (b : I → ℝ) : (I → ℂ) →ₗ[ℝ] (I → ℂ) where
  toFun z i := (b i : ℂ) * z i
  map_add' := by intro v w; ext i; simp [mul_add]
  map_smul' := by intro a v; ext i; simp [Complex.real_smul,mul_left_comm]

omit [Fintype I] in
theorem stretch_inverse {b : I → ℝ} (hb : ∀ i, 0 < b i) (z : I → ℂ) :
    stretch (fun i => (b i)⁻¹) (stretch b z) = z := by
  ext i
  change (↑(b i)⁻¹ : ℂ) * (↑(b i) * z i) = z i
  simp [(hb i).ne']

def dilate (a : I → ℝ) := stretch (fun i => Real.sqrt (1+a i))

theorem scaled_norm {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    ‖(↑(√(1+x)) : ℂ)*z‖^2 = (1+x)*‖z‖^2 := by
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem scaled_mass {x : ℝ} (hx : 0 ≤ x) :
    (∫ z : ℂ, weight (↑(√(1+x)) * z)) = (1+x)⁻¹ := by
  let g := fun t => exp (-(1+x)*t)/π
  have hd : -(1+x) < 0 := by linarith
  have hi : IntegrableOn g (Ioi 0) := (integrableOn_exp_mul_Ioi hd 0).div_const _
  have h := (polar_radial (g := g) (by unfold g; fun_prop) hi).2
  unfold g at h
  simp only [weight,scaled_norm hx,← neg_mul]
  rw [h,integral_div,integral_exp_mul_Ioi hd,mul_zero,exp_zero]
  field_simp

theorem dilate_mass {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∫ z, gaussian (dilate a z)) = (∏ i, (1+a i))⁻¹ := by
  change (∫ z : I → ℂ, ∏ i, weight (↑(√(1+a i)) * z i)) = _
  rw [integral_fintype_prod_volume_eq_prod (fun i z => weight (↑(√(1+a i)) * z)),
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => scaled_mass (ha i)

theorem dilate_integral {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    {f : (I → ℂ) → ℝ} (hc : Continuous f) (hi : Integrable f) :
    Integrable (fun z => (∏ i, (1+a i)) * f (dilate a z)) ∧
      (∫ z, (∏ i, (1+a i)) * f (dilate a z)) = ∫ z, f z := by
  have h (i : I) : 0 < √(1+a i) := Real.sqrt_pos.mpr (by linarith [ha i])
  have he := (linear_change (dilate a) _ (stretch_inverse h)
    gaussian_cont gaussian_integrable).2
  rw [dilate_mass ha,gaussian_total,mul_one] at he
  obtain ⟨hl,ht⟩ := linear_change (dilate a) _ (stretch_inverse h) hc hi
  refine ⟨hl.const_mul _,?_⟩
  rw [integral_const_mul,ht,← he,mul_inv_cancel_left₀ (Finset.prod_pos
    (fun i _ => (by linarith [ha i] : 0 < 1+a i))).ne']

end Tilt
end Lieb
