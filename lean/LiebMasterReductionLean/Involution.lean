module

public import LiebMasterReductionLean.Gaussian

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

def proj (v z : I → ℂ) := star v ⬝ᵥ z

def square (v : I → ℂ) : ℝ := ∑ i, ‖v i‖^2

theorem square_cast (v : I → ℂ) : (square v : ℂ) = proj v v := by
  simp [square,proj,dotProduct,Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

theorem proj_unit {v : I → ℂ} (hv : square v = 1) : proj v v = 1 := by
  rw [← square_cast,hv,Complex.ofReal_one]

def changeCoord (v z : I → ℂ) (w : ℂ) := z + (w - proj v z) • v

theorem proj_change (u v z : I → ℂ) (w : ℂ) :
    proj u (changeCoord v z w) = proj u z + (w - proj v z) * proj u v := by
  rw [changeCoord,proj,dotProduct_add,dotProduct_smul]
  rfl

theorem proj_change_unit {v : I → ℂ} (hv : square v = 1) (z : I → ℂ) (w : ℂ) :
    proj v (changeCoord v z w) = w := by
  rw [proj_change,proj_unit hv,mul_one,add_sub_cancel]

theorem square_change {v : I → ℂ} (hv : square v = 1) (z : I → ℂ) (w : ℂ) :
    square (changeCoord v z w) + ‖proj v z‖^2 = square z + ‖w‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_add,square_cast,square_cast,
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self,proj_change]
  have hh (u : I → ℂ) : proj (changeCoord v z w) u =
      proj z u + star (w - proj v z) * proj v u := by
    simp only [changeCoord,proj,star_add,star_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
  have h : proj z v = star (proj v z) := Matrix.star_dotProduct _ _
  rw [hh,hh,proj_unit hv,h,star_sub,Complex.star_def]
  ring

def interchange (v : I → ℂ) : ((I → ℂ) × ℂ) →ₗ[ℂ] ((I → ℂ) × ℂ) where
  toFun p := (changeCoord v p.1 p.2,proj v p.1)
  map_add' := by
    intro x y
    simp only [changeCoord,proj,Prod.fst_add,Prod.snd_add,dotProduct_add,Prod.mk_add_mk]
    congr 1
    rw [add_sub_add_comm,add_smul]
    abel
  map_smul' := by
    intro a x
    simp only [changeCoord,proj,Prod.smul_fst,Prod.smul_snd,dotProduct_smul,
      RingHom.id_apply,Prod.smul_mk,smul_add,smul_smul]
    congr 1
    rw [← smul_sub,smul_eq_mul]

theorem interchange_twice {v : I → ℂ} (hv : square v = 1) :
    Function.Involutive (interchange v) := by
  rintro ⟨z,w⟩
  change (changeCoord v (changeCoord v z w) (proj v z),proj v (changeCoord v z w)) = (z,w)
  rw [proj_change_unit hv]
  change (changeCoord v z w + (proj v z - proj v (changeCoord v z w)) • v,w) = _
  rw [proj_change_unit hv, changeCoord,add_assoc, ← add_smul,sub_add_sub_cancel,sub_self,
    zero_smul,add_zero]

theorem weight_change {v : I → ℂ} (hv : square v = 1) (z : I → ℂ) (w : ℂ) :
    gaussian (changeCoord v z w) * weight (proj v z) = gaussian z * weight w := by
  rw [gaussian_sum,gaussian_sum,weight,weight,div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add,
    ← neg_add, ← neg_add]
  rw [← square, square_change hv]
  rfl

end Tilt
end Lieb
