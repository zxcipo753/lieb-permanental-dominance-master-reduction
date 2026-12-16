module

public import LiebMasterReductionLean.Involution
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

theorem volume_involution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (L : E →ₗ[ℝ] E) (hi : Function.Involutive L) :
    MeasurePreserving L ∧ MeasurableEmbedding L := by
  have he : L.comp L = LinearMap.id := LinearMap.ext hi
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have hn : |LinearMap.det L| = 1 := by
    have h := congrArg abs hd
    rw [abs_mul,abs_one] at h
    nlinarith [abs_nonneg (LinearMap.det L)]
  have hm := L.continuous_of_finiteDimensional.measurable
  refine ⟨⟨hm,?_⟩,?_⟩
  · rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _
      (show LinearMap.det L ≠ 0 from left_ne_zero_of_mul_eq_one hd),
      abs_inv,hn,inv_one,ENNReal.ofReal_one,one_smul]
  let e : E ≃ᵐ E := ⟨⟨L,L,hi,hi⟩,hm,hm⟩
  exact e.measurableEmbedding

theorem interchange_preserving {v : I → ℂ} (hv : square v = 1) :
    MeasurePreserving (interchange v) ∧ MeasurableEmbedding (interchange v) := by
  let : Measure.IsAddHaarMeasure (volume : Measure ((I → ℂ) × ℂ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  exact volume_involution ((interchange v).restrictScalars ℝ) (interchange_twice hv)

def joint (v : I → ℂ) (f : (I → ℂ) → ℝ) (p : (I → ℂ) × ℂ) :=
  f (changeCoord v p.1 p.2) * gaussian p.1 * weight p.2

theorem condition {v : I → ℂ} (hv : square v = 1) {f : (I → ℂ) → ℝ}
    (h : Integrable (fun z => f z * gaussian z)) :
    Integrable (joint v f) ∧
      (∫ z, f z * gaussian z) = ∫ p, joint v f p := by
  let g := fun p : (I → ℂ) × ℂ => f p.1 * gaussian p.1 * weight p.2
  have he : joint v f = g ∘ interchange v := by
    ext p
    change _ = f (changeCoord v p.1 p.2) * gaussian (changeCoord v p.1 p.2) * weight (proj v p.1)
    rw [joint,mul_assoc,mul_assoc,weight_change hv]
  obtain ⟨hm,hi⟩ := interchange_preserving hv
  rw [he]
  refine ⟨(hm.integrable_comp_emb hi).mpr (h.mul_prod unit_law.1),?_⟩
  rw [show (∫ p, (g ∘ interchange v) p) = ∫ p, g p from hm.integral_comp hi g]
  unfold g
  rw [Measure.volume_eq_prod,integral_prod_mul (fun z => f z * gaussian z) weight, unit_law.2,mul_one]

theorem projection_law {v : I → ℂ} (hv : square v = 1) {g : ℂ → ℝ}
    (h : Integrable (fun w => g w * weight w)) :
    Integrable (fun z => g (proj v z) * gaussian z) ∧
    (∫ z, g (proj v z) * gaussian z) = ∫ w, g w * weight w := by
  let G := fun p : (I → ℂ) × ℂ => gaussian p.1 * (g p.2 * weight p.2)
  let F := fun z => g (proj v z) * gaussian z
  have he : (fun p : (I → ℂ) × ℂ => F p.1 * weight p.2) = G ∘ interchange v := by
    ext p
    change _ = gaussian (changeCoord v p.1 p.2) * (g (proj v p.1) * weight (proj v p.1))
    rw [mul_left_comm,weight_change hv, ← mul_assoc]
  obtain ⟨hm,hi⟩ := interchange_preserving hv
  have ht : Integrable (fun p : (I → ℂ) × ℂ => F p.1 * weight p.2) (volume.prod volume) := by
    rw [he]
    exact (hm.integrable_comp_emb hi).mpr (gaussian_integrable.mul_prod h)
  constructor
  · have hu := ht.integral_prod_left
    simp only [integral_const_mul,unit_law.2,mul_one] at hu
    exact hu
  have hh := hm.integral_comp hi G
  change (∫ p, (G ∘ interchange v) p) = ∫ p, G p at hh
  rw [← he, Measure.volume_eq_prod, integral_prod_mul F weight,unit_law.2,mul_one] at hh
  unfold G at hh
  rw [integral_prod_mul gaussian (fun w => g w * weight w), gaussian_total,one_mul] at hh
  exact hh

end Tilt
end Lieb
