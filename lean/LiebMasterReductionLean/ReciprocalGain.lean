module

public import LiebMasterReductionLean.DensityTrial

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Marginal
open Tilt
variable {n d b : ℕ}

theorem two_trials (X Y : ArrayM d n) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ D : Square d, D.PosDef ∧
      (↑(n+1 : ℕ) : ℝ) *
        ((Xᴴ * D * X).permanent.re * (Yᴴ * D⁻¹ * Y).permanent.re) ≤
      (firstPrice (Xᴴ * X) (Xᴴ * Y) (Yᴴ * Y)).re + ε*c := by
  obtain ⟨U,a,hu,hv,ha,hd⟩ := density_basis X
  refine ⟨(density (Uᴴ * Y)).trace.re,?_⟩
  intro ε he
  let u := trial n a ε
  let D := U * diagReal u * Uᴴ
  have hp := trial_pos ha he n
  have hm : D.PosDef := metric_positive hu hp
  refine ⟨D,hm,?_⟩
  have hl : (Xᴴ * D * X).permanent.re ≤ 1 := by
    rw [show D = _ from rfl,rotate_metric]
    exact trial_left _ hd ha he
  have hr : 0 ≤ (Yᴴ * D⁻¹ * Y).permanent.re :=
    (Complex.nonneg_iff.mp (permanent_nonneg (hm.inv.posSemidef.conjTranspose_mul_mul_same Y))).1
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr hl) (Nat.cast_nonneg _)).trans ?_
  have hh := trial_right (Uᴴ * Y) ha he
  rw [← hd,density_product,rotate_gram _ _ hu,rotate_gram _ _ hu,rotate_gram _ _ hu] at hh
  rw [show D = _ from rfl,metric_inverse hu hv hp,rotate_metric]
  exact hh

theorem remove_error {r s c : ℝ} (h : ∀ ε : ℝ, 0 < ε → r ≤ s + ε*c) : r ≤ s := by
  by_contra! he
  let ε := (r-s)/(1+|c|)
  have hp : 0 < ε := div_pos (sub_pos.mpr he) (by positivity)
  have hm : ε * (1+|c|) = r-s := div_mul_cancel₀ _ (by positivity)
  linarith only [hm,h ε hp,mul_le_mul_of_nonneg_left (le_abs_self c) hp.le,hp]

end Marginal

/-- The second estimate in (ov4), before division by the diagonal
permanents. The single-slot test with inverse density needs no
nonsingularity or ambient dimension restriction. -/
theorem reciprocal_first {n d b : ℕ} (X : Lists d (n+1) b) (i j : Fin b) :
    (↑(n+1 : ℕ) : ℝ) * reciprocal X i j ^ 2 ≤
      (firstPrice (block (Xᴴ * X) i i) (block (Xᴴ * X) i j) (block (Xᴴ * X) j j)).re := by
  obtain ⟨c,hc⟩ := Marginal.two_trials (packet X i) (packet X j)
  rw [packet_gram,packet_gram,packet_gram]
  apply Marginal.remove_error (c:=c)
  intro ε he
  obtain ⟨D,hd,hh⟩ := hc ε he
  have hp : 0 ≤ reciprocal X i j := (maxPD_nonneg _).trans (pd_reciprocal X i j)
  have hs := pow_le_pow_left₀ hp (reciprocal_le_trial X i j ⟨D,hd⟩) 2
  have hx := permanent_nonneg (hd.posSemidef.conjTranspose_mul_mul_same (packet X i))
  have hy := permanent_nonneg (hd.inv.posSemidef.conjTranspose_mul_mul_same (packet X j))
  rw [metricTrial,Real.sq_sqrt (mul_nonneg (Complex.nonneg_iff.mp hx).1 (Complex.nonneg_iff.mp hy).1)] at hs
  exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans hh

end Lieb
