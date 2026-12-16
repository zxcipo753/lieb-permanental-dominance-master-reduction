module

public import LiebMasterReductionLean.Edges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

/- The ten variables label the edges 01,02,03,04,12,13,14,23,24,34.
   Group the terms of the permanent by the number of moved labels. -/
variable (a b c d e f g h i j : ℝ)

def energy := a^2 + b^2 + c^2 + d^2 + e^2 +
    f^2 + g^2 + h^2 + i^2 + j^2
def disjoint := (a*h)^2 + (a*i)^2 + (a*j)^2 + (b*f)^2 + (b*g)^2 +
    (b*j)^2 + (c*e)^2 + (c*g)^2 + (c*i)^2 + (d*e)^2 +
    (d*f)^2 + (d*h)^2 + (e*j)^2 + (f*i)^2 + (g*h)^2
def adjacent := (a*b)^2 + (a*c)^2 + (a*d)^2 + (a*e)^2 + (a*f)^2 +
    (a*g)^2 + (b*c)^2 + (b*d)^2 + (b*e)^2 + (b*h)^2 +
    (b*i)^2 + (c*d)^2 + (c*f)^2 + (c*h)^2 + (c*j)^2 +
    (d*g)^2 + (d*i)^2 + (d*j)^2 + (e*f)^2 + (e*g)^2 +
    (e*h)^2 + (e*i)^2 + (f*g)^2 + (f*h)^2 + (f*j)^2 +
    (g*i)^2 + (g*j)^2 + (h*i)^2 + (h*j)^2 + (i*j)^2
def triples := 2 * (h*i*j + e*f*h + e*g*i + f*g*j + a*b*e +
    a*c*f + a*d*g + b*c*h + b*d*i + c*d*j)
def quads := disjoint a b c d e f g h i j + 2 * (e*g*h*j + e*f*i*j + f*g*h*i + a*c*e*h + a*d*e*i +
    a*b*f*h + a*d*f*j + a*b*g*i + a*c*g*j + b*d*h*j +
    b*c*i*j + b*c*e*f + b*d*e*g + c*d*h*i + c*d*f*g)
def quints := 2 * (a*a*h*i*j + a*b*e*j*j + a*d*e*h*j + a*c*e*i*j +
    a*b*f*i*j + a*c*f*i*i + a*d*f*h*i + a*b*g*h*j +
    a*c*g*h*i + a*d*g*h*h + b*b*f*g*j + b*d*e*f*j +
    b*c*f*g*i + b*d*f*f*i + b*c*e*g*j + b*c*g*g*h +
    b*d*f*g*h + c*d*e*e*j + c*c*e*g*i + c*d*e*f*i +
    c*d*e*g*h + d*d*e*f*h)

def total := 1 + energy a b c d e f g h i j + triples a b c d e f g h i j +
    quads a b c d e f g h i j + quints a b c d e f g h i j

theorem triangle_cost (x y z : ℝ) :
    6*x*y*z ≤ (x^2+y^2+z^2)/4 + 4*((x*y)^2+(x*z)^2+(y*z)^2) := by
  linarith only [sq_nonneg (x/2-2*y*z),sq_nonneg (y/2-2*x*z),sq_nonneg (z/2-2*x*y)]

theorem fifth_cost (x y : ℝ) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 3/4) :
    2*x*y*z ≤ 3/4*(x^2+y^2) := by
  linarith only [mul_nonneg hz.1 (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr hz.2) (add_nonneg (sq_nonneg x) (sq_nonneg y))]

set_option maxHeartbeats 1500000 in
theorem triples_bound :
    triples a b c d e f g h i j ≤ energy a b c d e f g h i j/4 + 4/3*(adjacent a b c d e f g h i j) := by
  unfold triples energy adjacent
  linarith only [triangle_cost h i j, triangle_cost e f h, triangle_cost e g i,
    triangle_cost f g j, triangle_cost a b e, triangle_cost a c f,
    triangle_cost a d g, triangle_cost b c h, triangle_cost b d i,
    triangle_cost c d j]

set_option maxHeartbeats 1500000 in
theorem quads_bound :
    quads a b c d e f g h i j ≤ 3*(disjoint a b c d e f g h i j) := by
  unfold quads disjoint
  linarith only [sq_nonneg (e*j - g*h), sq_nonneg (e*j - f*i),
    sq_nonneg (f*i - g*h), sq_nonneg (a*h - c*e),
    sq_nonneg (a*i - d*e), sq_nonneg (a*h - b*f),
    sq_nonneg (a*j - d*f), sq_nonneg (a*i - b*g),
    sq_nonneg (a*j - c*g), sq_nonneg (b*j - d*h),
    sq_nonneg (b*j - c*i), sq_nonneg (b*f - c*e),
    sq_nonneg (b*g - d*e), sq_nonneg (c*i - d*h),
    sq_nonneg (c*g - d*f)]

set_option maxHeartbeats 2000000 in
theorem quints_bound
    (ha : 0 ≤ a ∧ a ≤ 3/4) (hb : 0 ≤ b ∧ b ≤ 3/4) (hc : 0 ≤ c ∧ c ≤ 3/4) (hd : 0 ≤ d ∧ d ≤ 3/4) (he : 0 ≤ e ∧ e ≤ 3/4)
    (hf : 0 ≤ f ∧ f ≤ 3/4) (hg : 0 ≤ g ∧ g ≤ 3/4) (hh : 0 ≤ h ∧ h ≤ 3/4) (hi : 0 ≤ i ∧ i ≤ 3/4) (hj : 0 ≤ j ∧ j ≤ 3/4) :
    quints a b c d e f g h i j ≤ 9/4*(disjoint a b c d e f g h i j) := by
  unfold quints disjoint
  linarith only [fifth_cost (a*i) (a*j) hh, fifth_cost (b*j) (e*j) ha,
    fifth_cost (a*h) (d*e) hj, fifth_cost (c*i) (e*j) ha,
    fifth_cost (b*j) (f*i) ha, fifth_cost (a*i) (f*i) hc,
    fifth_cost (a*h) (d*f) hi, fifth_cost (a*j) (g*h) hb,
    fifth_cost (a*i) (c*g) hh, fifth_cost (a*h) (d*h) hg,
    fifth_cost (b*f) (b*g) hj, fifth_cost (b*f) (d*e) hj,
    fifth_cost (b*g) (c*i) hf, fifth_cost (d*f) (f*i) hb,
    fifth_cost (b*j) (c*e) hg, fifth_cost (b*g) (g*h) hc,
    fifth_cost (b*f) (g*h) hd, fifth_cost (c*e) (e*j) hd,
    fifth_cost (c*g) (c*i) he, fifth_cost (c*e) (d*f) hi,
    fifth_cost (c*g) (d*h) he, fifth_cost (d*e) (d*h) hf, sq_nonneg (a*j)]

end Five
end Lieb
