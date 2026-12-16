module

public import LiebMasterReductionLean.Faces

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def coords (e : Edges) : Fin 6 → ℂ := ![e.p,e.q,e.r,e.a,e.b,e.c]

theorem coords_sum (e : Edges) : ∑ i, ‖coords e i‖^2 = S e := by
  norm_num [coords,S,N,Fin.sum_univ_succ]
  ring

theorem face_cauchy (e f : Edges) : (faceDot e f).im ^ 2 ≤ S e * S f := by
  have h : faceDot e f = ∑ i, coords e i * coords f i := by
    norm_num [coords,faceDot,Fin.sum_univ_succ]
    ring
  have he := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖coords e i‖)
    (fun i => ‖coords f i‖)
  rw [coords_sum,coords_sum] at he
  have hu : |(faceDot e f).im| ≤ Real.sqrt (S e) * Real.sqrt (S f) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [h]
    exact (norm_sum_le _ _).trans (by simpa only [norm_mul] using he)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rwa [sq_abs,mul_pow, Real.sq_sqrt (S_nonneg _),Real.sq_sqrt (S_nonneg _)] at hh

theorem imaginary_bound (e : Edges) :
    3*(T e).im^2 ≤ S e * ((S e)^2/3 - 2 * H e)/3 := by
  have h := face_cauchy e (faces e (· - ·))
  rw [face_im] at h
  have he : S (faces e (· - ·)) ≤ (S e)^2/3 - 2*H e := by
    linarith only [minus_squares e,opposite e]
  linarith only [h,mul_le_mul_of_nonneg_left he (S_nonneg e)]

end Quartet
end Lieb
