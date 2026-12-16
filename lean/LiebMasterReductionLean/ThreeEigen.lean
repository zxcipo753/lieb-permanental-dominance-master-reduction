module

public import LiebMasterReductionLean.QuartetTrace

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

theorem centered_lower {x y z v : ℝ} (hv : 0 ≤ v)
    (ht : x+y+z = 0) (hs : x^2+y^2+z^2 = 6*v^2) : 0 ≤ x+2*v := by
  have h : x^2 ≤ (2*v)^2 := by
    nlinarith only [hs,sq_nonneg (y-z),congrArg (fun t : ℝ => t^2) (show x = -(y+z) by linarith)]
  have he := sq_le_sq.mp h
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*v)] at he
  linarith only [(abs_le.mp he).1]

/-- The centered three-point moment inequality. The lower support
touches at the spectrum (-2v,v,v). -/
theorem centered_cube {x y z v : ℝ} (hv : 0 ≤ v)
    (ht : x+y+z = 0) (hs : x^2+y^2+z^2 = 6*v^2) :
    -6*v^3 ≤ x^3+y^3+z^3 := by
  have hx := centered_lower hv ht hs
  have hy := centered_lower (x := y) (y := x) (z := z) hv (by linarith) (by linarith)
  have hz := centered_lower (x := z) (y := x) (z := y) hv (by linarith) (by linarith)
  linarith only [mul_nonneg hx (sq_nonneg (x-v)),mul_nonneg hy (sq_nonneg (y-v)),
    mul_nonneg hz (sq_nonneg (z-v)),congrArg (· * v^2) ht]

theorem three_safe {e : Edges} (hd : (corr e).det = 0) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : x+y+z = 4)
    (hs : x^2+y^2+z^2 = 4+2*S e) (hc : x^3+y^3+z^3 = 4+6*S e+6*(T e).re) :
    Safe (S e) (T e).re (H e) := by
  rcases le_total (S e) 2 with h|h
  · have hm : 0 ≤ 3*S e-2 := by
      linarith only [ht,hs,sq_nonneg (3*x-4),sq_nonneg (3*y-4),sq_nonneg (3*z-4)]
    let v := Real.sqrt (3*S e-2)
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have he : v^2 = 3*S e-2 := Real.sq_sqrt hm
    have hh := centered_cube (x := 3*x-4) (y := 3*y-4) (z := 3*z-4) hv
      (by linarith only [ht]) (by linarith only [ht,hs,he])
    apply safe_small hd hv
    · linarith only [he]
    · linarith only [hh,he,ht,hs,hc]
    · nlinarith only [he,h,hv]
  refine safe_large h ?_ ?_
  · nlinarith only [congrArg (fun t : ℝ => t^2) ht,hs,
      mul_nonneg hx hy,mul_nonneg hy hz,mul_nonneg hx hz]
  have he : x*y*z = 4-2*S e + 2*(T e).re := by
    linear_combination ((x+y+z)^2 + 4*(x+y+z) + 16 - 3*(x^2+y^2+z^2))/6 * ht
      - 2 * hs + hc / 3
  linarith only [he,mul_nonneg (mul_nonneg hx hy) hz]

theorem singular_safe {e : Edges} (h : (corr e).PosSemidef) (hd : (corr e).det = 0) :
    Safe (S e) (T e).re (H e) := by
  have he := spectral_data h.isHermitian
  let u := h.isHermitian.eigenvalues
  have hn (i) : 0 ≤ u i := h.eigenvalues_nonneg i
  have hp := h.isHermitian.det_eq_prod_eigenvalues
  rw [hd] at hp
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hp.symm
  have hi' : u i = 0 := Complex.ofReal_eq_zero.mp hi
  change (∑ i, u i) = _ ∧ (∑ i, (u i)^2) = _ ∧ (∑ i, (u i)^3) = _ at he
  fin_cases i
  · change u 0 = 0 at hi'
    norm_num [Fin.sum_univ_four,hi'] at he
    exact three_safe hd (hn 1) (hn 2) (hn 3) he.1 he.2.1 he.2.2
  · change u 1 = 0 at hi'
    norm_num [Fin.sum_univ_four,hi'] at he
    exact three_safe hd (hn 0) (hn 2) (hn 3) he.1 he.2.1 he.2.2
  · change u 2 = 0 at hi'
    norm_num [Fin.sum_univ_four,hi'] at he
    exact three_safe hd (hn 0) (hn 1) (hn 3) he.1 he.2.1 he.2.2
  · change u 3 = 0 at hi'
    norm_num [Fin.sum_univ_four,hi'] at he
    exact three_safe hd (hn 0) (hn 1) (hn 2) he.1 he.2.1 he.2.2

end Quartet
end Lieb
