module

public import LiebMasterReductionLean.SmallQuartet

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

theorem harmonic_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : a+b+c+d = 4) :
    4*(a*b*c*d) ≤ a*b*c+a*b*d+a*c*d+b*c*d := by
  have he := congrArg (· * (a*b*c+a*b*d+a*c*d+b*c*d)) ht
  linarith only [he,mul_nonneg (sq_nonneg (a-b)) (mul_nonneg hc hd),
    mul_nonneg (sq_nonneg (a-c)) (mul_nonneg hb hd), mul_nonneg (sq_nonneg (a-d)) (mul_nonneg hb hc),
    mul_nonneg (sq_nonneg (b-c)) (mul_nonneg ha hd), mul_nonneg (sq_nonneg (b-d)) (mul_nonneg ha hc),
    mul_nonneg (sq_nonneg (c-d)) (mul_nonneg ha hb)]

theorem eigen_harmonic {e : Edges} (hp : (corr e).PosSemidef) :
    4*(corr e).det.re ≤ 4 - 2*S e + 2*(T e).re := by
  let h := hp.isHermitian
  let l := h.eigenvalues
  have h₁ : (corr e).det.re = ∏ i, l i := by
    rw [h.det_eq_prod_eigenvalues]
    change (∏ i, (l i:ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have hs := spectral_data h
  change (∑ i, l i) = _ ∧ (∑ i, (l i)^2) = _ ∧ (∑ i, (l i)^3) = _ at hs
  rw [h₁,Fin.prod_univ_four]
  simp only [Fin.sum_univ_four] at hs
  have he (i) : 0 ≤ l i := hp.eigenvalues_nonneg i
  refine (harmonic_four (he 0) (he 1) (he 2) (he 3) hs.1).trans (le_of_eq ?_)
  linear_combination (((l 0+l 1+l 2+l 3)^2 + 4*(l 0+l 1+l 2+l 3) + 16 -
    3*((l 0)^2+(l 1)^2+(l 2)^2+(l 3)^2))/6) * hs.1 - 2 * hs.2.1 + hs.2.2 / 3

theorem price_general (e : Edges) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re ≤
      1/2 + (S e)^2/8 + 5*S e/6 - 2*(T e).re + (corr e).det.re/2 - Q e/8 := by
  let z := (2 * (χ cycle).im)*(T e).im
  let y := S (faces e (· - ·))
  have hz : z^2 ≤ S e * y / 3 := by
    have he := face_cauchy e (faces e (· - ·))
    rw [face_im] at he
    unfold z y
    rw [mul_pow,(primitive (root_eq hn)).2.1]
    linarith only [he]
  have h : 0 ≤ S e/3 + y/4 := add_nonneg (by exact div_nonneg (S_nonneg _) (by norm_num))
    (div_nonneg (S_nonneg _) (by norm_num))
  have he : -z ≤ S e/3+y/4 := by
    apply le_of_sq_le_sq _ h
    linarith only [hz,sq_nonneg (S e/3-y/4)]
  rw [line_formula e hn,det_corr,Complex.ofReal_re]
  unfold z y at he
  linarith only [minus_squares e,he]

theorem price_large {e : Edges} (hp : (corr e).PosSemidef) (hs : 2 ≤ S e)
    {χ : A4 →* ℂ} (hn : χ ≠ 1) : (lineSum χ (corr e)).re ≤ 8/3 := by
  have hd := (Complex.nonneg_iff.mp hp.det_nonneg).1
  linarith only [price_general e hn,eigen_harmonic hp, hd,Q_nonneg e,hs,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (energy_le hp))]

theorem large_variance {e : Edges} (hp : (corr e).PosSemidef) (hs : 2 ≤ S e)
    (hu : S e ≤ 3) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr e)).re ≤ 8/3 + 5/4*(S e-2) - Q e/4 := by
  have h : Q e ≤ (S e-2)^2 + 8*(T e).re - 4*(corr e).det.re := by
    rw [det_corr,Complex.ofReal_re]
    linarith only [plus_squares e,S_nonneg (faces e (· + ·))]
  have hd := (Complex.nonneg_iff.mp hp.det_nonneg).1
  linarith only [price_general e hn,eigen_harmonic hp,h,hd,hs,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)]

end Quartet
end Lieb
