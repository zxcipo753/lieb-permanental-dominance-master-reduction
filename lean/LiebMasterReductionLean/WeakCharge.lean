module

public import LiebMasterReductionLean.QuadraticLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis
open Real PairScale
open PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine

def amount (s c u : ℝ) := c+k s*c^2+u
def charge (s c u : ℝ) := k s*c*Panels.J (k s*c+u/c)
def penalty (s c d u v : ℝ) :=
  log (offset s c d + 2*coeff s^2) + charge s c u + charge s d v +
    loss (coeff s) (adjusted s c d) (amount s c u) (amount s d v)

namespace Split
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L) (P : Trial n) {M : Square n}

theorem eval_decompose (he : P.T = ((k s:ℝ):ℂ) • S.matrix S.f + M) (i : Fin n) :
    (rotate S P.T i i).re = k s*S.f i + (rotate S M i i).re := by
  have h : rotate S P.T = ((k s:ℝ):ℂ) • (diagReal S.f) + rotate S M := by
    rw [he,← rotate_self S S.f]
    simp only [rotate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [h,Matrix.add_apply,Complex.add_re,Matrix.smul_apply,smul_eq_mul,
    diagReal,diagonal_apply_eq,← Complex.ofReal_mul,Complex.ofReal_re]

theorem amounts (he : P.T = ((k s:ℝ):ℂ) • S.matrix S.f + M) :
    R.A₁ P = amount s R.c (R.U M) ∧ R.A₂ P = amount s R.d (R.V M) := by
  rw [A₁,A₂,P.moved_square,P.moved_square,eval_decompose P he,eval_decompose P he,
    U,V,amount,amount,c,d]
  constructor <;> ring

theorem cost (he : P.T = ((k s:ℝ):ℂ) • S.matrix S.f + M) :
    P.charge (((k s:ℝ):ℂ) • S.matrix S.f) ≤
      charge s R.c (R.U M) + charge s R.d (R.V M) := by
  have h₁ := P.projection_charge S R.i
  have h₂ := P.projection_charge S R.j
  rw [eval_decompose P he] at h₁ h₂
  have hk := k_pos R.params.pos
  have he₁ : R.U M / R.c = (rotate S M R.i R.i).re :=
    mul_div_cancel_left₀ _ R.cp.ne'
  have he₂ : R.V M / R.d = (rotate S M R.j R.j).re :=
    mul_div_cancel_left₀ _ R.dp.ne'
  rw [Trial.charge,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,R.total_load,U,V,
    charge,charge,he₁,he₂,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hk.le R.cp.le))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hk.le R.dp.le))

end Split

end WeakAxis
end Lieb
