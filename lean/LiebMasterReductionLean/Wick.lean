module

public import LiebMasterReductionLean.WordCount

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

variable {I : Type} [Fintype I]

variable {K : Type} [Fintype K] [DecidableEq K]

theorem expand_integrand (Y : Matrix I K ℂ) (z : I → ℂ) :
    (↑((∏ i, ‖proj (fun k => Y k i) z‖^2) * gaussian z) : ℂ) =
      ∑ x : K → I, ∑ y : K → I, coeff Y x * star (coeff Y y) * paired x y z := by
  have he : (↑(∏ i, ‖proj (fun k => Y k i) z‖^2) : ℂ) =
      (∏ i, proj (fun k => Y k i) z) * star (∏ i, proj (fun k => Y k i) z) := by
    rw [Complex.ofReal_prod,star_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul,he,expand_forms,star_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [paired,star_mul]
  ring

variable [DecidableEq I]

theorem wick (Y : Matrix I K ℂ) :
    (↑(∫ z, (∏ i, ‖proj (fun k => Y k i) z‖^2) * gaussian z) : ℂ) = (Yᴴ * Y).permanent := by
  have hi (x y : K → I) := (paired_integrable x y).const_mul (coeff Y x * star (coeff Y y))
  have hj (x : K → I) := integrable_finsetSum Finset.univ fun y _ => hi x y
  rw [← integral_complex_ofReal,← match_permanent]
  simp_rw [expand_integrand]
  rw [integral_finsetSum _ (fun x _ => hj x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, paired_integral]

omit [Fintype K] [DecidableEq K] [DecidableEq I] in
theorem gram_unit {Y : Matrix I K ℂ} (hu : ∀ i, (Yᴴ * Y) i i = 1) (i : K) :
    square (fun k => Y k i) = 1 := by
  apply Complex.ofReal_injective
  rw [square_cast,Complex.ofReal_one]
  simpa only [proj,dotProduct,Pi.star_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] using hu i

/-- The covariance inequality for any finite number of unit columns,
including repeated or linearly dependent columns. -/
theorem gaussian_permanent (Y : Matrix I K ℂ) (hu : ∀ i, (Yᴴ * Y) i i = 1)
    (a : I → ℝ) (ha : ∀ k, 0 ≤ a k) :
    (∑ i, phi (∑ k, ‖Y k i‖^2 * a k)) - ∑ k, (a k - log (1+a k)) ≤
      log (Yᴴ * Y).permanent.re := by
  have h := gaussian_bound (v := fun i k => Y k i) (gram_unit hu) ha
  have he := congrArg Complex.re (wick Y)
  rw [Complex.ofReal_re] at he
  rw [he] at h
  exact (le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h

end Tilt

theorem gaussian_tilt : GaussianTilt := fun _ _ _ Y h a ha => Tilt.gaussian_permanent Y h a ha

/-- Theorem 1.2, including arbitrary singular Grams, all positive packet
counts, both permanent chains and the full range of diagonal prices. -/
theorem quintic_fifth_norm : QuinticFifthNorm := quintic_of_tilt gaussian_tilt

end Lieb
