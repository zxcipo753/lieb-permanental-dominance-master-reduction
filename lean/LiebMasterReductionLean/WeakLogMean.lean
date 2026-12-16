module

public import LiebMasterReductionLean.TrialProjection

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L)


variable (P : Trial n) {X : Columns n}

def A₁ := R.c*square (P.moved S R.i)
def A₂ := R.d*square (P.moved S R.j)

theorem point_form (b : ℝ) (z : Fin n → ℂ) :
    R.quadraticTerm b (P.point z) = 1+
      Laplace.energy (P.moved S R.i) (P.moved S R.j) (2*coeff s*R.c) (2*b*R.d) z := by
  rw [quadraticTerm,P.moved_proj,P.moved_proj,Laplace.energy,add_assoc]

theorem quadratic_mean (b : ℝ) :
    Mean (fun z => R.quadraticTerm b (P.point z)) (1+2*coeff s*R.A₁ P+2*b*R.A₂ P) := by
  refine ((Mean.const 1).add (Laplace.energy_mean (P.moved S R.i) (P.moved S R.j)
    (2*coeff s*R.c) (2*b*R.d))).change (fun z => (R.point_form P b z).symm) ?_
  unfold A₁ A₂
  ring

theorem quadratic_cont (b : ℝ) : Continuous (fun z => R.quadraticTerm b (P.point z)) := by
  simp_rw [R.point_form P]
  exact continuous_const.add (Laplace.energy_cont _ _ _ _)

theorem quadratic_log {b : ℝ} (hb : 0 ≤ b) :
    Mean (fun z => log (R.quadraticTerm b (P.point z))) (P.result (R.quadraticTerm b)) :=
  (R.quadratic_mean P b).logarithm (R.quadratic_cont P b) zero_lt_one
    (fun _ => R.quadratic_one hb _)

theorem numerator_log (hp : 0 < (Xᴴ*X).permanent.re) :
    Mean (fun z => log (R.numerator X R.b (P.point z))) (P.result (R.numerator X R.b)) := by
  have h := (R.quadratic_mean P R.b).add ((P.normalized_mean_at X).mul (2*coeff s^2))
  exact h.logarithm ((R.quadratic_cont P R.b).add
    (continuous_const.mul ((normalized_cont hp).comp P.point_continuous))) zero_lt_one
    (fun _ => R.numerator_one R.bp.le hp _)

end WeakAxis.Split

namespace WeakAxis
def loss (a b x y : ℝ) := 2*(a-b)*y*Laplace.K (2*a*x) (2*(a+b)*y)
end WeakAxis

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine Resolvent
variable {n : ℕ} {S : Spectrum n} {s L : ℝ} (R : Split S s L) (P : Trial n) {X : Columns n}

theorem quadratic_loss :
    P.result (R.quadraticTerm (coeff s)) - P.result (R.quadraticTerm R.b) ≤
      loss (coeff s) R.b (R.A₁ P) (R.A₂ P) := by
  have h₁ := R.quadratic_log P R.ap.le
  have h₂ := R.quadratic_log P R.bp.le
  rw [← (h₁.sub h₂).value]
  simp_rw [R.point_form P]
  have := R.ap
  have := R.cp
  have := R.dp
  have := R.bp
  have ht := Laplace.loss (P.moved S R.i) (P.moved S R.j)
    (by positivity : 0 ≤ 2*coeff s*R.c) (by positivity : 0 ≤ 2*R.b*R.d)
    (by gcongr; exact R.b_upper.le : 2*R.b*R.d ≤ 2*coeff s*R.d)
  refine ht.trans_eq ?_
  rw [loss,A₁,A₂,show 2*coeff s*R.d-2*R.b*R.d = 2*(coeff s-R.b)*R.d by ring,
    show 2*coeff s*R.d+2*R.b*R.d = 2*(coeff s+R.b)*R.d by ring]
  simp only [mul_assoc]

theorem actual_mean (hL : 0 < L) (hu : ∀ i, (Xᴴ*X) i i = 1)
    (hp : 0 < (Xᴴ*X).permanent.re) (h : S.matrix S.f = ((L/2:ℝ):ℂ) • (X*Xᴴ))
    (he : L^2 * (Xᴴ*X).permanent.re = 2) :
    (∑ i, C (coeff s*L*(1+eval P.T X i))) - loss (coeff s) R.b (R.A₁ P) (R.A₂ P)
      ≤ P.result (R.numerator X R.b) := by
  have ha := P.linear_product hu (mul_pos R.ap hL)
  rw [← R.numerator_product h he] at ha
  have h₁ := R.quadratic_log P R.ap.le
  have h₂ := R.quadratic_log P R.bp.le
  have ht := (ha.sub (R.numerator_log P hp)).le (h₁.sub h₂) (fun _ => R.log_loss hp _)
  linarith only [ht,R.quadratic_loss P]

end WeakAxis.Split
end Lieb
