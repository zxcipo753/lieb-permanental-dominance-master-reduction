module

public import LiebMasterReductionLean.WeakSplit

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L)


abbrev c := S.f R.i
abbrev d := S.f R.j
abbrev e := offset s R.c R.d
abbrev b := adjusted s R.c R.d

theorem cp : 0 < R.c := by linarith [show 0.5 ≤ R.c from R.major]
theorem dp : 0 < R.d := R.params.dp
include R in
theorem ap : 0 < coeff s := coeff_pos R.params.pos
theorem unit : R.c^2+R.d^2 = 1 := S.pair_unit R.cp.ne' R.dp.ne' R.ne

theorem sum {M : Type} [AddCommMonoid M] (v : Fin n → M) (h : ∀ k, S.f k = 0 → v k = 0) :
    ∑ k, v k = v R.i + v R.j := S.sum_two R.cp.ne' R.dp.ne' R.ne v h

theorem zero {l : Fin n} (hi : l ≠ R.i) (hj : l ≠ R.j) : S.f l = 0 :=
  S.zero_else R.cp.ne' R.dp.ne' R.ne hi hj

theorem denom : 0 < 1-2*R.d^2 := by
  have h : R.d ≤ 0.35 := R.params.cap
  nlinarith [R.dp]

theorem ep : 0 < R.e := by
  have := R.cp
  have := R.ap
  exact div_pos (by positivity) R.denom

theorem bp : 0 < R.b := mul_pos R.dp R.ep

theorem b_upper : R.b < coeff s := by
  have hf : (1+2*coeff s*L)*R.d < coeff s := R.fails
  change R.d*((1+2*coeff s*R.c)/(1-2*R.d^2)) < _
  rw [← mul_div_assoc,div_lt_iff₀ R.denom]
  linarith only [hf,congrArg (fun z => coeff s*z*R.d) R.total]

theorem e_eq : R.e = 1+2*coeff s*R.c+2*R.b*R.d := by
  have hh : R.e*(1-2*R.d^2) = 1+2*coeff s*R.c := div_mul_cancel₀ _ R.denom.ne'
  rw [show R.b = R.d*R.e from rfl]
  linarith only [hh]

theorem major_cap : coeff s ≤ R.e*R.c := by
  have h₁ : 0.5 ≤ R.c^2 := by nlinarith [R.unit,R.dp,show R.d ≤ 0.35 from R.params.cap]
  rw [R.e_eq]
  have hh := R.cp
  have := R.dp
  have := R.bp
  linarith only [mul_le_mul_of_nonneg_left h₁ R.ap.le,hh,
    show 0 ≤ R.b*R.d*R.c by positivity]

def linear (a b : ℝ) (i : Fin n) := 2*(if i = R.j then b else a)*S.f i

theorem linear_sum (a b : ℝ) : ∑ i, R.linear a b i = 2*a*R.c+2*b*R.d := by
  rw [R.sum _ (by intro k hk; simp [linear,hk])]
  simp [linear,R.ne]

theorem linear_upper (i : Fin n) : R.linear (coeff s) R.b i ≤ R.e*(2*S.f i^2) := by
  by_cases hi : i = R.i
  · rw [hi,linear,ite_eq_right R.ne]
    linarith only [mul_le_mul_of_nonneg_right R.major_cap R.cp.le]
  by_cases hj : i = R.j
  · rw [hj,linear,ite_eq_left rfl,show R.b = R.d*R.e from rfl,d]
    exact le_of_eq (by ring)
  simp [linear,R.zero hi hj]

theorem linear_nn (i : Fin n) : 0 ≤ R.linear (coeff s) R.b i := by
  have := R.ap
  have := R.bp
  have := S.nn i
  unfold linear
  split <;> positivity

end WeakAxis.Split
end Lieb
