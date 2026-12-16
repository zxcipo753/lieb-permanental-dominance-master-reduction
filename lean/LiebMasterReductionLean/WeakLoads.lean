module

public import LiebMasterReductionLean.SenderMix

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L)


def U (M : Square n) := R.c * (rotate S M R.i R.i).re
def V (M : Square n) := R.d * (rotate S M R.j R.j).re
def net (M : Square n) := R.U M + (1-beta s R.d)*R.V M

theorem U_nn {M : Square n} (hm : M.PosSemidef) : 0 ≤ R.U M :=
  mul_nonneg R.cp.le (Complex.nonneg_iff.mp ((rotate_psd S hm).diag_nonneg (i:=R.i))).1

theorem V_nn {M : Square n} (hm : M.PosSemidef) : 0 ≤ R.V M :=
  mul_nonneg R.dp.le (Complex.nonneg_iff.mp ((rotate_psd S hm).diag_nonneg (i:=R.j))).1

theorem total_load (M : Square n) :
    (S.matrix S.f * M).trace.re = R.U M + R.V M := by
  rw [trace_local,R.sum _ (by intro i hi; simp [hi])]
  rfl

theorem net_scale (M : Square n) (a : ℝ) : R.net ((a:ℂ) • M) = a * R.net M := by
  simp only [net,U,V,rotate,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem net_sum {I : Type} (u : Finset I) (A : I → Square n) :
    R.net (∑ l ∈ u, A l) = ∑ l ∈ u, R.net (A l) := by
  simp only [net,U,V,rotate,Matrix.sum_mul,Matrix.sum_apply,Complex.re_sum,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem net_mix (Y : Spectrum n) (v : Fin n → ℝ) :
    R.net (Y.matrix v) = R.c*S.mix Y R.i v+(1-beta s R.d)*(R.d*S.mix Y R.j v) := by
  rw [net,U,V,S.mix_rotate,S.mix_rotate]

theorem dot_mix (Y : Spectrum n) :
    S.dot Y S.f Y.f = R.c*S.mix Y R.i Y.f+R.d*S.mix Y R.j Y.f := by
  rw [← Spectrum.trace_overlap,R.total_load,U,V,S.mix_rotate,S.mix_rotate]

theorem full (Y : Spectrum n) {w r : ℝ} (hw : 0 ≤ w)
    (he : w ≤ S.dot Y S.f Y.f) (hr : WeakAxis.T R.d w ≤ r) (hp : w^2/r ≤ PairScale.phi s) :
    (H s R.d-beta s R.d*R.d)*(w^2/r) ≤ R.net (Y.matrix Y.f)*PairScale.phi s := by
  rw [R.dot_mix Y] at he
  have h₁ := S.mix_nn Y R.i Y.nn
  have h₂ := S.mix_nn Y R.j Y.nn
  have h₃ := (S.mix_le Y R.j Y.cap)
  have ht : w^2/r ≤ price R.d w := div_le_div_of_nonneg_left (sq_nonneg _) (T_pos _ _) hr
  have hb := R.params.tilt_mono (mul_nonneg R.cp.le h₁) (mul_nonneg R.dp.le h₂)
    (mul_le_of_le_one_right R.dp.le h₃) he
  rw [R.net_mix]
  exact (R.params.tilted hw ht hp).trans (mul_le_mul_of_nonneg_right hb (phi_pos R.params.pos).le)

end WeakAxis.Split
end Lieb
