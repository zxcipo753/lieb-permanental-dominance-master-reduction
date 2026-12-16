module

public import LiebMasterReductionLean.FixedLog
public import LiebMasterReductionLean.FourthReward

/-! A uniform quadratic test for two intervals of the balance parameter.
All fields are scaled by 10^12. -/
@[expose] public section
noncomputable section
open Real Lieb.Fixed
namespace Lieb.Reduction.Fourth

structure Band where
  a : ℤ
  u : ℤ
  h : ℤ
  d : ℤ

def test (p q : Band) : Bool :=
  let U := p.u*q.u
  let H := (p.h+q.h)*unit
  let A := (p.a+q.a)*U^2
  let D := 2*p.d*q.d*unit
  let M := min U (min (p.h*unit) (q.h*unit))
  let B := 776160000000*U*unit^2
  let T := A+D*H-B
  decide (0 < D) && decide (0 ≤ A*H) &&
    (decide (T ≤ 0) || decide (T^2 ≤ 4*D*(A*H)) ||
      (decide (2*D*M ≤ T) && decide (0 ≤ A*H-T*M+D*M^2)))

theorem quadratic {D C T M x : ℝ} (hd : 0 < D) (hc : 0 ≤ C)
    (ht : T ≤ 0 ∨ T^2 ≤ 4*D*C ∨ 2*D*M ≤ T ∧ 0 ≤ C-T*M+D*M^2)
    (hx : 0 ≤ x) (hm : x ≤ M) : 0 ≤ C-T*x+D*x^2 := by
  rcases ht with h|h|⟨h,h'⟩
  · exact add_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h hx).trans hc))
      (by positivity)
  · apply nonneg_of_mul_nonneg_right _ hd
    linarith only [h,sq_nonneg (2*D*x-T)]
  linarith only [h',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm),
    mul_nonneg hd.le (sq_nonneg (M-x))]

theorem tested {p q : Band} (ht : test p q = true)
    {w : ℝ} (hw : 0 ≤ w) (h₁ : w ≤ val p.h) (h₂ : w ≤ val q.h)
    (h₃ : w ≤ val p.u * val q.u) :
    let U := val p.u * val q.u
    0 ≤ ((val p.a+val q.a)*U^2-2*val p.d*val q.d*w) * (val p.h+val q.h-w) +
      0.77616*U*w := by
  let U := p.u*q.u
  let H := (p.h+q.h)*unit
  let A := (p.a+q.a)*U^2
  let D := 2*p.d*q.d*unit
  let M := min U (min (p.h*unit) (q.h*unit))
  let B := 776160000000*U*unit^2
  let T := A+D*H-B
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from ht.1.1)
  have hc : 0 ≤ (A:ℝ)*H := by exact_mod_cast (show 0 ≤ A*H from ht.1.2)
  have hh : (T:ℝ) ≤ 0 ∨ (T:ℝ)^2 ≤ 4*D*((A:ℝ)*H) ∨
      2*(D:ℝ)*M ≤ T ∧ 0 ≤ (A:ℝ)*H-(T:ℝ)*M+(D:ℝ)*M^2 := by
    exact_mod_cast (show T ≤ 0 ∨ T^2 ≤ 4*D*(A*H) ∨ 2*D*M ≤ T ∧ 0 ≤ A*H-T*M+D*M^2 from
      or_assoc.mp ht.2)
  have hu := unit_pos
  have hm : w * (unit:ℝ)^2 ≤ M := by
    unfold M U
    push_cast
    unfold val at h₁ h₂ h₃
    refine le_min ?_ (le_min ?_ ?_) <;> field_simp at h₁ h₂ h₃ ⊢ <;> linarith only [h₁,h₂,h₃]
  have hz := quadratic hd hc hh (by positivity) hm
  dsimp only [T,B,A,D,H,U] at hz
  push_cast at hz
  dsimp only [val]
  apply nonneg_of_mul_nonneg_right _ (pow_pos hu 7)
  convert hz using 1
  field_simp
  norm_num [unit]
  ring

end Lieb.Reduction.Fourth
