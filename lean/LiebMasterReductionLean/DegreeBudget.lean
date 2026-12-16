module

public import LiebMasterReductionLean.ProjectionProduct
public import LiebMasterReductionLean.Convolution

/-!
# A character-degree bound for the comparison

The translate matrix of an irreducible character, scaled by its
degree divided by the group order, is an orthogonal projection.
Pair its complement with the product kernel of the Gram matrix.
-/

@[expose] public section
noncomputable section
open Matrix Equiv Finset Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ G V}

theorem character_convolution (hi : ρ.IsIrreducible) (i j : G) :
    (ρ.character 1 * (Nat.card G : ℂ)⁻¹) *
      ∑ k, ρ.character (k*i⁻¹) * ρ.character (j*k⁻¹) = ρ.character (j*i⁻¹) := by
  have hh := congrArg (fun p : End ℂ V => LinearMap.trace ℂ V (ρ (j*i⁻¹) * p))
    (Inertia.own_element ρ hi)
  simp only [Inertia.element,mul_smul_comm,map_smul,smul_eq_mul,Finset.mul_sum,
    map_sum,mul_one,← map_mul ρ] at hh
  rw [mul_sum]
  refine Eq.trans ?_ hh
  apply Fintype.sum_equiv ((Equiv.mulRight i⁻¹).trans (Equiv.inv G))
  intro k
  change _ = _ * (ρ.character (k*i⁻¹)⁻¹⁻¹ * ρ.character (j*i⁻¹*(k*i⁻¹)⁻¹))
  rw [inv_inv,_root_.mul_inv_rev,inv_inv,mul_assoc j,inv_mul_cancel_left]

theorem complement_positive (hi : ρ.IsIrreducible) :
    Positive (fun g => (if g = 1 then (1:ℂ) else 0) -
      (ρ.character 1 * (Nat.card G : ℂ)⁻¹) * ρ.character g) := by
  let a := ρ.character 1 * (Nat.card G : ℂ)⁻¹
  let P : Matrix G G ℂ := a • Matrix.of fun i j => ρ.character (j*i⁻¹)
  have ha : 0 ≤ a := mul_nonneg (Inertia.degree_pos ρ hi).le (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hp : P.PosSemidef := (character_facts ρ).1.smul ha
  have he : P * P = P := by
    ext i j
    simp only [P,Matrix.mul_apply,Matrix.smul_apply,of_apply,smul_eq_mul]
    rw [← character_convolution hi i j,mul_sum,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold a
    ring
  have h : (1 - P).PosSemidef := by
    have h₁ := posSemidef_conjTranspose_mul_self (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,hp.isHermitian.eq,sub_mul,one_mul,
      mul_sub,mul_one,he,sub_self,sub_zero] at h₁
  unfold Positive
  convert h using 1
  ext i j
  simp [P,a,Matrix.one_apply,mul_inv_eq_one,eq_comm]

theorem degree_bound {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {σ : Representation ℂ H V} (hi : σ.IsIrreducible)
    {A : Matrix I I ℂ} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    σ.character 1 ^ 2 * immanant σ.character A ≤ (Nat.card H : ℂ) := by
  have hh := ((complement_positive hi).product (positive_term hp H.subtype)).total
  have he : term A ((1:H).val) = 1 := by simp [term,hu]
  simp only [Subgroup.subtype_apply,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true,he,mul_assoc,← mul_sum,sub_nonneg] at hh
  have hc : (0:ℂ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hd := Inertia.degree_pos σ hi
  rw [immanant,sq,← mul_assoc,mul_inv_cancel_right₀ hd.ne']
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp
  rw [inv_mul_cancel₀ hc.ne',mul_left_comm]
  exact hh

end Lieb.Reduction
