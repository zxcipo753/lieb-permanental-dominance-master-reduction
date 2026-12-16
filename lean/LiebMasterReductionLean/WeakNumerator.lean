module

public import LiebMasterReductionLean.WeakMixture

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L)


abbrev normPrice := R.e+2*coeff s^2

def quadraticTerm (b : ℝ) : Weight n := fun z =>
  1 + 2*coeff s*R.c*‖proj (column S R.i) z‖^2 + 2*b*R.d*‖proj (column S R.j) z‖^2

def numerator (X : Columns n) (b : ℝ) : Weight n :=
  fun z => R.quadraticTerm b z + 2*coeff s^2 * normalized X z

theorem norm_pos : 0 < R.normPrice := add_pos_of_pos_of_nonneg R.ep (by positivity)

theorem linear_eq (b : ℝ) (z : Fin n → ℂ) :
    R.quadraticTerm b z = 1 + quad (S.matrix (R.linear (coeff s) b)) z := by
  rw [S.quadratic,R.sum _ (by intro k hk; simp [linear,hk])]
  simp only [quadraticTerm,linear,ite_eq_right R.ne,ite_true,add_assoc]

theorem numerator_eq (X : Columns n) (b : ℝ) :
    R.numerator X b = Spectrum.quartic X (S.matrix (R.linear (coeff s) b)) (coeff s) := by
  funext z
  rw [numerator,R.linear_eq,Spectrum.quartic]

theorem numerator_product {X : Columns n} (h : S.matrix S.f = ((L/2:ℝ):ℂ) • (X*Xᴴ))
    (hp : L^2 * (Xᴴ*X).permanent.re = 2) :
    R.numerator X (coeff s) = ∏ i, linearTerm (coeff s*L) X i := by
  rw [R.numerator_eq,← S.quartic_product h hp (coeff s)]
  rw [show R.linear (coeff s) (coeff s) = fun i => (2*coeff s)*S.f i by
    funext i; simp [linear]]

theorem below {X : Columns n} (hu : ∀ i, (Xᴴ*X) i i = 1)
    (hp : 0 < (Xᴴ*X).permanent.re) (hf : S.matrix S.f = F X) :
    Below (R.normPrice⁻¹ • R.numerator X R.b) (normalized X) := by
  rw [R.numerator_eq]
  exact S.quartic_below hu hp hf _ (by rw [R.linear_sum,← add_assoc,R.e_eq])
    R.linear_nn R.linear_upper _

theorem quadratic_one {b : ℝ} (hb : 0 ≤ b) (z : Fin n → ℂ) :
    1 ≤ R.quadraticTerm b z := by
  have := R.ap
  have := R.cp
  have := R.dp
  unfold quadraticTerm
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem quadratic_le (z : Fin n → ℂ) :
    R.quadraticTerm R.b z ≤ R.quadraticTerm (coeff s) z := by
  have := R.dp
  have := R.b_upper
  unfold quadraticTerm
  gcongr

theorem normalized_nn {X : Columns n} (hp : 0 < (Xᴴ*X).permanent.re) (z : Fin n → ℂ) :
    0 ≤ normalized X z := mul_nonneg (inv_nonneg.mpr hp.le) ((Cone.atom X).nn z)

theorem numerator_one {X : Columns n} {b : ℝ} (hb : 0 ≤ b)
    (hp : 0 < (Xᴴ*X).permanent.re) (z : Fin n → ℂ) : 1 ≤ R.numerator X b z :=
  (R.quadratic_one hb z).trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (normalized_nn hp z)))

theorem log_loss {X : Columns n} (hp : 0 < (Xᴴ*X).permanent.re) (z : Fin n → ℂ) :
    log (R.numerator X (coeff s) z) - log (R.numerator X R.b z) ≤
      log (R.quadraticTerm (coeff s) z) - log (R.quadraticTerm R.b z) := by
  have h₁ := zero_lt_one.trans_le (R.numerator_one R.ap.le hp z)
  have h₂ := zero_lt_one.trans_le (R.numerator_one R.bp.le hp z)
  have h₃ := zero_lt_one.trans_le (R.quadratic_one R.ap.le z)
  have h₄ := zero_lt_one.trans_le (R.quadratic_one R.bp.le z)
  rw [← Real.log_div h₁.ne' h₂.ne',← Real.log_div h₃.ne' h₄.ne']
  apply Real.log_le_log (div_pos h₁ h₂)
  rw [div_le_div_iff₀ h₂ h₄,numerator,numerator]
  linarith only [mul_le_mul_of_nonneg_left (R.quadratic_le z)
    (mul_nonneg (show 0 ≤ 2*coeff s^2 by positivity) (normalized_nn hp z))]

end WeakAxis.Split
end Lieb
