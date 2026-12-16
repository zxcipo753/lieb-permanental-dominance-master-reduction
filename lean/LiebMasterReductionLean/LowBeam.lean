module

public import LiebMasterReductionLean.LowJetPos

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

def beam (b : ℝ) (M : Square d) (v : Fin d → ℂ) : Jet.Field d :=
  fun z => ⟨affine b M z,proj z (M *ᵥ v),quad M v⟩

theorem beam_add (M N : Square d) (b c : ℝ) (v z) :
    beam (b+c) (M+N) v z = (beam b M v z).plus (beam c N v z) := by
  apply Jet.ext <;> simp only [beam,Jet.plus,affine,quad,proj,add_mulVec,
    dotProduct_add,Complex.add_re]
  ring

theorem beam_scale (M : Square d) (t : ℝ) (v z) :
    beam 0 ((t:ℂ) • M) v z = (beam 0 M v z).times t := by
  apply Jet.ext <;> simp only [beam,Jet.times,affine,quad,proj,smul_mulVec,
    dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul,zero_add]

theorem beam_null (hb : 0 ≤ b) (v : Fin d → ℂ) : Jet.From v (beam b 0 v) := by
  let Y := (0 : Matrix (Fin d) (Fin 0) ℂ)
  have he : beam b 0 v = fun z => (Jet.source Y v z).times b := by
    funext z
    simp [beam,affine,quad,proj,Jet.source,Jet.simple,poly,grad,Jet.times]
  rw [he]
  exact (Jet.From.atom Y).scale hb

theorem axis_mul (u v : Fin d → ℂ) : axis u *ᵥ v = proj u v • u := by
  rw [axis,vecMulVec_mulVec]
  ext i
  simp [proj,mul_comm]

theorem beam_axis (u v : Fin d → ℂ) : Jet.From v (beam 0 (axis u) v) := by
  let Y := Matrix.of (fun i (_ : Fin 1) => u i)
  have he : beam 0 (axis u) v = Jet.source Y v := by
    funext z
    have ht : proj z (axis u *ᵥ v) = proj u v*star (proj u z) := by
      rw [axis_mul,proj,dotProduct_smul,smul_eq_mul,Matrix.star_dotProduct z u];rfl
    simp [beam,affine,axis_value,ht,Jet.source,Jet.simple,poly,grad,Y]
  rw [he]
  exact Jet.From.atom Y

def vector (P : Trial d) (i : Fin d) : Fin d → ℂ := fun j => P.U.val j i

theorem mat_as_sum (P : Trial d) (u : Fin d → ℝ) :
    P.mat u = ∑ i, (u i : ℂ) • axis (vector P i) := by
  ext i j
  rw [Trial.mat,Matrix.mul_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diagReal,mul_diagonal,conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    axis,vecMulVec_apply,Pi.star_apply,vector,vector]
  ring

end Low
end Lieb
