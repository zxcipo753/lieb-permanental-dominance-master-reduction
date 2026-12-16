module

public import LiebMasterReductionLean.QuartetExpansions

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def faces (e : Edges) (f : ℂ → ℂ → ℂ) : Edges where
  p := f (e.c * star e.q) (star e.r * e.b)
  q := f (e.a * star e.r) (star e.p * star e.c)
  r := f (star e.b * star e.p) (star e.q * star e.a)
  a := f (e.q * star e.r) (star e.b * e.c)
  b := f (star e.a * star e.c) (star e.r * e.p)
  c := f (e.p * star e.q) (star e.b * e.a)

def faceDot (e d : Edges) :=
  e.p*d.p + e.q*d.q + e.r*d.r + e.a*d.a + e.b*d.b + e.c*d.c

theorem face_im (e : Edges) :
    (faceDot e (faces e (· - ·))).im = 3*(T e).im := by
  have h : faceDot e (faces e (· - ·)) - star (faceDot e (faces e (· - ·))) =
      3 * (T e - star (T e)) := by
    simp only [faceDot,faces,T,star_add,star_mul,star_sub,star_star]
    ring
  have he := congrArg Complex.im h
  norm_num at he
  linarith only [he]

set_option maxHeartbeats 1000000 in
theorem minus_squares (e : Edges) :
    2*S (faces e (· - ·)) + 4*D e + Q e + 4*H e = S e ^ 2 := by
  apply Complex.ofReal_injective
  simp only [S,faces,Q,D,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_pow,N_cast,star_sub,star_mul,star_star]
  rw [H,twice_re]
  norm_num [cycles]
  ring

set_option maxHeartbeats 1000000 in
theorem plus_squares (e : Edges) :
    2*S (faces e (· + ·)) + 4*D e + Q e - 4*H e = S e ^ 2 := by
  apply Complex.ofReal_injective
  simp only [S,faces,Q,D,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_pow,N_cast,star_add,star_mul,star_star]
  rw [H,twice_re]
  norm_num [cycles]
  ring

theorem opposite (e : Edges) : S e ^ 2 / 3 ≤ 4*D e + Q e := by
  unfold S Q D
  linarith only [sq_nonneg (N e.p + N e.a - (N e.q + N e.b)),
    sq_nonneg (N e.q + N e.b - (N e.r + N e.c)),
    sq_nonneg (N e.r + N e.c - (N e.p + N e.a))]

theorem cycle_bounds (e : Edges) :
    -(S e)^2 / 6 ≤ H e ∧ H e ≤ (S e)^2 / 6 := by
  constructor
  · linarith only [plus_squares e, opposite e,S_nonneg (faces e (· + ·))]
  linarith only [minus_squares e, opposite e,S_nonneg (faces e (· - ·))]

end Quartet
end Lieb
