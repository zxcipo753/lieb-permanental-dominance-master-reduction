module

public import LiebMasterReductionLean.LowPull

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal

theorem expected_nn (h : Cone d H) : 0 ≤ expected H :=
  (Mean.const 0).le h.mean h.nn

def compress (a : Fin d → ℝ) := diagReal (fun i => (√(1+a i))⁻¹)

theorem compress_left {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (z) :
    compress a *ᵥ dilate a z = z := by
  have h (i) : 0 < √(1+a i) := sqrt_pos.mpr (by linarith [ha i])
  rw [← dilate_eq,mulVec_mulVec]
  have he : compress a * plus a = 1 := by
    rw [compress,plus,root,diagReal,diagReal,diagonal_mul_diagonal]
    simp [fun i => (h i).ne']
  rw [he,one_mulVec]

theorem weighted_diag {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (h : Cone d H) :
    ∃ m, Mean (fun z => H z * exp (-quad (diagReal a) z)) m ∧
      m ≤ expected H * (∏ i, (1+a i))⁻¹ := by
  let G := pull (compress a) H
  have hg := pull_cone (compress a) h
  have he : pull (plus a) G = H := by
    funext z
    simp only [G,pull,dilate_eq,compress_left ha]
  have hl : expected G ≤ expected H := (plus_growth hg ha).trans_eq (congrArg expected he)
  let u := ∏ i, (1+a i)
  have hu : 0 < u := Finset.prod_pos fun i _ => by linarith [ha i]
  let f := fun z => G z * gaussian z
  have hd := dilate_integral ha (f:=f) (hg.continuous.mul gaussian_cont) hg.mean.integrable
  have hi (z) : H z * exp (-quad (diagReal a) z) * gaussian z =
      u⁻¹ * (u * f (dilate a z)) := by
    rw [inv_mul_cancel_left₀ hu.ne',mul_assoc,Laplace.gaussian_quad ha]
    unfold f G
    rw [pull,compress_left ha]
  refine ⟨u⁻¹ * expected G,⟨?_,?_⟩,?_⟩
  · simp_rw [hi]
    exact hd.1.const_mul _
  · simp_rw [hi]
    rw [integral_const_mul,show (∫ z, u * f (dilate a z)) = _ from hd.2]
    rfl
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hl (inv_pos.mpr hu).le

end Low
end Lieb
