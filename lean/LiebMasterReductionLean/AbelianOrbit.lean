module

public import LiebMasterReductionLean.SplitOrbit
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Eliminating abelian orbit images

On an abelian permutation image, the line comparisons alone imply the regular
convolution bound. Thus a proper invariant set with abelian image can be
deleted by smaller-degree induction without any classification of the image.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb.Reduction

theorem positive_of_lines {G : Type} [CommGroup G] [Fintype G] (f : G → ℂ)
    (hf : ∀ χ : G →* ℂ, 0 ≤ ∑ g, χ g * f g) : Positive f := by
  let D := AddChar (Additive G) ℂ
  let w (ψ : D) : G →* ℂ :=
    { toFun := fun g => ψ (Additive.ofMul g)
      map_one' := ψ.map_zero_eq_one
      map_mul' := fun g h => ψ.map_add_eq_mul (Additive.ofMul g) (Additive.ofMul h) }
  have orth (g : G) : ∑ ψ : D, w ψ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
    simpa [D,w] using AddChar.sum_apply_eq_ite (Additive.ofMul g)
  let a (ψ : D) := ∑ g : G, w ψ g⁻¹ * f g
  have ha (ψ : D) : 0 ≤ a ψ := hf ((w ψ).comp (invMonoidHom : G →* G))
  let M (ψ : D) := Matrix.of fun g h : G => w ψ (h * g⁻¹)
  have hm (ψ : D) : (M ψ).PosSemidef := by
    have h := (character_facts (lineRep (w ψ))).1
    rw [line_character] at h
    exact h
  have he (x : G) : ∑ ψ : D, a ψ * w ψ x = (Fintype.card G : ℂ) * f x := by
    simp only [a, Finset.sum_mul,mul_right_comm _ (f _),← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,orth,inv_mul_eq_one,ite_mul,zero_mul]
    simp
  have hc : 0 < (Fintype.card G : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : (∑ ψ : D, a ψ • M ψ).PosSemidef :=
    posSemidef_sum _ fun ψ _ => (hm ψ).smul (ha ψ)
  unfold Positive
  convert hm'.smul (inv_nonneg.mpr hc.le) using 1
  ext g h
  simp only [Matrix.sum_apply, Matrix.smul_apply, M,of_apply,smul_eq_mul,he,
    inv_mul_cancel_left₀ hc.ne']

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem vector_abelian (hu : Upper H) (ha : IsMulCommutative H)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) : VectorAt H A := by
  let : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun g h => isMulCommutative_iff.mp ha g h }
  apply positive_of_lines
  intro χ
  have he := upper_all hu hp (lineRep χ)
  rw [line_character, immanant, map_one, inv_one,one_mul] at he
  simpa only [mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,map_one,one_mul,sub_nonneg] using he

theorem Minimal.nonabelian_part (h : Minimal H) {s : Set I} (hn : s.Nonempty)
    (hc : sᶜ.Nonempty) (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) :
    ¬ IsMulCommutative (action H s hs).range := by
  have : Nonempty s := hn.to_subtype
  have : Nonempty ↥sᶜ := hc.to_subtype
  have hl : Fintype.card s < Fintype.card I := by
    rw [← Fintype.card_congr (Equiv.Set.sumCompl s),Fintype.card_sum]
    exact Nat.lt_add_of_pos_right Fintype.card_pos
  intro ha
  exact h.no_vector_set s hn hs (fun _ hp => vector_abelian (h.degree s hl _) ha hp)

end Lieb.Reduction
