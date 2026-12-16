module

public import LiebMasterReductionLean.WeakLoads

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L)


theorem mix_cost (Y : Spectrum n) (v : Fin n → ℝ) :
    (R.c*S.mix Y R.i v+R.d*S.mix Y R.j v)^2 ≤
      (1+s+R.d)*R.net (Y.matrix (fun j => v j^2)) := by
  rw [R.net_mix]
  have hd : 0 ≤ 1-beta s R.d := sub_nonneg.mpr R.params.beta_le.le
  have hs := R.params.pos
  have := R.dp
  have he := R.params.average_sq R.cp.le (S.cap R.i) (S.mix Y R.i v) (S.mix Y R.j v)
  rw [mul_assoc (1-beta s _)] at he
  refine he.trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (S.mix_square Y R.i v) R.cp.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.mix_square Y R.j v) R.dp.le) hd))
    (by positivity)

theorem net_G (Y : Spectrum n) {t : ℝ} (ht : 0 < t) :
    R.net (Y.matrix (Y.G t)) =
      R.c*S.mix Y R.i (Y.kept t)+(1-beta s R.d)*(R.d*S.mix Y R.j (Y.kept t)) +
      2/t*R.net (Y.matrix (fun j => Y.cut t j ^ 2)) := by
  rw [R.net_mix,R.net_mix,S.mix_G Y R.i ht,S.mix_G Y R.j ht]
  ring

theorem clipped (Y : Spectrum n) {t w r : ℝ} (ht : 0 < t) (ht' : t ≤ 0.1)
    (hw : 0 ≤ w) (he : w ≤ S.dot Y S.f Y.f) (hr : WeakAxis.T R.d w ≤ r)
    (hp : w^2/r ≤ PairScale.phi s) :
    0.6*(H s R.d-beta s R.d*R.d)*(w^2/r) ≤ R.net (Y.matrix (Y.G t))*PairScale.phi s := by
  have h₀ : 1 ≤ r := (T_one _ _).trans hr
  have h₁ := mul_nonneg R.cp.le (S.mix_nn Y R.i (Y.kept_nn t))
  have h₂ := mul_nonneg R.dp.le (S.mix_nn Y R.j (Y.kept_nn t))
  have h₃ := add_nonneg (mul_nonneg R.cp.le (S.mix_nn Y R.i (Y.cut_nn t)))
    (mul_nonneg R.dp.le (S.mix_nn Y R.j (Y.cut_nn t)))
  have h₄ := mul_le_of_le_one_right R.dp.le (S.mix_le Y R.j (Y.kept_cap t))
  have hz : 0 ≤ R.net (Y.matrix (fun j => Y.cut t j ^ 2)) := by
    have hps := Y.matrix_psd (fun j => Y.cut t j ^ 2) (fun _ => sq_nonneg _)
    exact add_nonneg (R.U_nn hps)
      (mul_nonneg (sub_nonneg.mpr R.params.beta_le.le) (R.V_nn hps))
  rw [R.net_G Y ht]
  refine R.params.together hw ?_ h₁ h₂ h₃ h₄ h₀ hr hp ht ht' hz (R.mix_cost Y (Y.cut t))
  rw [R.dot_mix Y,S.mix_sum Y R.i t,S.mix_sum Y R.j t] at he
  linarith only [he]

end WeakAxis.Split
end Lieb
