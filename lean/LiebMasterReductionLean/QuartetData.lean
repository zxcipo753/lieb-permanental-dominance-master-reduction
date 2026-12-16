module

public import LiebMasterReductionLean.QuartetGroup
public import LiebMasterReductionLean.FiveArray

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

structure Edges where
  p : ℂ
  q : ℂ
  r : ℂ
  a : ℂ
  b : ℂ
  c : ℂ

def readEdges (G : Square 4) : Edges :=
  ⟨G 0 1,G 0 2,G 0 3,G 2 3,G 1 3,G 1 2⟩

def corr (e : Edges) : Square 4 :=
  !![1,e.p,e.q,e.r;
    star e.p,1,e.c,e.b;
    star e.q,star e.c,1,e.a;
    star e.r,star e.b,star e.a,1]

theorem corr_read {G : Square 4} (h : G.IsHermitian) (hu : ∀ i, G i i = 1) :
    corr (readEdges G) = G := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [corr,readEdges,hu] <;> exact h.apply _ _

def N (z : ℂ) := ‖z‖^2

def S (e : Edges) := N e.p + N e.q + N e.r + N e.a + N e.b + N e.c
def D (e : Edges) := N e.p * N e.a + N e.q * N e.b + N e.r * N e.c
def Q (e : Edges) := (N e.p - N e.a)^2 + (N e.q - N e.b)^2 + (N e.r - N e.c)^2

def T (e : Edges) :=
  e.p * e.c * star e.q + e.r * star e.b * star e.p +
    e.q * e.a * star e.r + e.b * star e.a * star e.c

def cycles (e : Edges) :=
  e.p * e.c * e.a * star e.r + e.p * e.b * star e.a * star e.q +
    e.q * star e.c * e.b * star e.r

def H (e : Edges) := 2*(cycles e).re

theorem N_nonneg (z : ℂ) : 0 ≤ N z := sq_nonneg _
theorem S_nonneg (e : Edges) : 0 ≤ S e := by unfold S N; positivity
theorem D_nonneg (e : Edges) : 0 ≤ D e := by unfold D N; positivity
theorem Q_nonneg (e : Edges) : 0 ≤ Q e := by unfold Q; positivity

theorem N_cast (z : ℂ) : (N z : ℂ) = z * star z := by
  rw [N,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem twice_re (z : ℂ) : (↑(2*z.re) : ℂ) = z + star z := by
  apply Complex.ext <;> simp
  ring

theorem primitive {z : ℂ} (h : z^2+z+1 = 0) :
    z.re = -1/2 ∧ (2*z.im)^2 = 3 ∧ z^2 = star z := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
    Complex.one_im,Complex.zero_re,Complex.zero_im] at hr hi
  have hn : z.im ≠ 0 := by
    intro he
    rw [he] at hr
    linarith only [hr,sq_nonneg (z.re+1/2)]
  have he : z.re = -1/2 := by
    apply (mul_right_cancel₀ hn)
    linarith only [hi]
  have hh : (2*z.im)^2 = 3 := by rw [he] at hr; linarith only [hr]
  refine ⟨he,hh,?_⟩
  rw [show z^2 = -z-1 by linear_combination h]
  apply Complex.ext <;> simp [he]
  ring

end Quartet
end Lieb
