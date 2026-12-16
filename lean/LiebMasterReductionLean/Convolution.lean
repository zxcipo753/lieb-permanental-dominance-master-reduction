module

public import LiebMasterReductionLean.CosetKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {G H I J : Type} [Group G] [Group H]

def Positive (f : G → ℂ) : Prop := (Matrix.of fun g h : G => f (h*g⁻¹)).PosSemidef

theorem Positive.pull {f : G → ℂ} (hf : Positive f) (p : H →* G) :
    Positive (fun h => f (p h)) := by
  unfold Positive
  simp_rw [map_mul,map_inv]
  exact Matrix.PosSemidef.submatrix hf p

theorem Positive.product {f a : G → ℂ} (hf : Positive f) (ha : Positive a) :
    Positive (fun g => f g * a g) :=
  Matrix.PosSemidef.hadamard hf ha

variable [Fintype G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem Positive.total {f : G → ℂ} (hf : Positive f) : 0 ≤ ∑ g, f g := by
  have hh := Matrix.PosSemidef.dotProduct_mulVec_nonneg hf (fun _ => 1)
  have he (g : G) : ∑ h, f (h*g⁻¹) = ∑ h, f h :=
    Equiv.sum_comp (Equiv.mulRight g⁻¹) f
  simp only [dotProduct,Pi.star_apply,star_one,mulVec,of_apply,one_mul,mul_one,he,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hpos : (0:ℂ) < (Fintype.card G : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht := mul_nonneg (inv_nonneg.mpr hpos.le) hh
  rwa [inv_mul_cancel_left₀ hpos.ne'] at ht

omit [Fintype G] [DecidableEq J] in
theorem positive_term {B : Matrix J J ℂ} (hb : B.PosSemidef) (q : G →* Perm J) :
    Positive (fun g => term B (q g)) := by
  have hh : Positive (fun g : Perm J => term B g) := by
    have he (g h : Perm J) : term B (h*g⁻¹) = ∏ r, B (g r) (h r) := by
      unfold term
      rw [← Equiv.prod_comp g (fun r => B r ((h*g⁻¹) r))]
      simp
    unfold Positive
    simp_rw [he]
    exact product_psd hb (fun g : Perm J => g) Finset.univ
  exact hh.pull q

/-- The regular convolution upper bound on a specified permutation image. -/
def VectorAt (T : Subgroup (Perm I)) (A : Matrix I I ℂ) : Prop :=
  Positive (fun g : T => (if g = 1 then A.permanent else 0) - term A g.val)

theorem vector_transfer {A : Matrix I I ℂ} (p : G →* Perm I)
    (ha : VectorAt p.range A) {f : G → ℂ} (hf : Positive f) :
    ∑ g, f g * term A (p g) ≤ (∑ g, if p g = 1 then f g else 0) * A.permanent := by
  have hx (g : G) : p.rangeRestrict g = 1 ↔ p g = 1 :=
    Subtype.ext_iff
  have hb := (hf.product (Positive.pull ha p.rangeRestrict)).total
  simp only [hx,MonoidHom.coe_rangeRestrict,mul_sub,mul_ite,mul_zero,
    Finset.sum_sub_distrib,sub_nonneg] at hb
  simpa only [Finset.sum_mul,ite_mul,zero_mul] using hb

end Reduction
end Lieb
