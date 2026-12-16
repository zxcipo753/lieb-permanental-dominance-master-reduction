module

public import LiebMasterReductionLean.Phi

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Panels
open Real Balance

theorem correction_deriv (w : ℝ) :
    HasDerivAt (fun t => correction t + primitive t) (derivative w) w := by
  have h := hasDerivAt_id' w
  have hd := (((h.pow 2).div_const 2).add ((h.pow 3).div_const 6)).sub ((h.pow 5).div_const 10)
  have h₁ := ((h.pow 5).const_mul 194040).add ((h.pow 6).const_mul 559020)
  have h₂ := (h₁.sub ((h.pow 7).const_mul 4462920)).add ((h.pow 8).const_mul 12085920)
  have h₃ := (h₂.sub ((h.pow 9).const_mul 16259320)).add ((h.pow 10).const_mul 10497564)
  have he := (h₃.sub ((h.pow 11).const_mul 2583000)).div_const 2772000
  convert hd.add he using 1
  · rfl
  · unfold derivative extra
    norm_num
    ring

theorem compare_origin (f g df dg : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (df t) t)
    (hg : ∀ t, 0 ≤ t → HasDerivAt g (dg t) t) (h0 : f 0 ≤ g 0)
    (hle : ∀ t, 0 < t → df t ≤ dg t) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ g x := by
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => g s - f s) (dg t - df t) t :=
    (hg t ht).sub (hf t ht)
  have hm : MonotoneOn (fun t => g t - f t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd _ (Set.mem_Ioi.mp ht).le).deriv]
    exact sub_nonneg.mpr (hle _ ht)
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hm (Set.mem_Ici.mpr le_rfl) hx hx))

theorem phi_small {x : ℝ} (hx : 0 ≤ x) : floorSmall x ≤ phi x := by
  refine compare_origin _ _ (fun t => 1 - 1/(1+t) - 5*t^4/4)
    (fun t => phiSlope t/(1+t)) ?_ (fun _ h => phi_deriv h) ?_ ?_ hx
  · intro t ht
    have h := hasDerivAt_id' t
    convert (h.sub ((h.const_add 1).log (by change 1+t ≠ 0; positivity))).sub
      ((h.pow 5).div_const 4) using 1
    · rfl
    · norm_num
  · norm_num [floorSmall,phi_zero]
  · intro t ht
    have hh := small_derivative ht
    unfold phiSlope
    have he : (t - t^2/(1+t)*density t)/(1+t) =
        1-1/(1+t) - (t/(1+t))^2*density t := by field_simp; ring
    rw [he]
    linarith only [hh]

def large (x : ℝ) :=
  log (1+x) - 578/1000 + (correction (1/(1+x)) + primitive (1/(1+x)))

theorem large_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt large (1/(1+x)-derivative (1/(1+x))/(1+x)^2) x := by
  have h := (hasDerivAt_id' x).const_add 1
  have hn : 1+x ≠ 0 := by positivity
  have hh := (hasDerivAt_const x (1:ℝ)).div h hn
  have he := (correction_deriv (1/(1+x))).comp x hh
  convert ((h.log hn).sub_const (578/1000)).add he using 1
  · rfl
  · ring

theorem phi_large {x : ℝ} (hx : 0 ≤ x) : floorLarge x ≤ phi x := by
  have hh : floorLarge x ≤ large x := by
    unfold floorLarge large
    exact add_le_add le_rfl (le_add_of_nonneg_right (primitive_nonneg hx))
  refine hh.trans (compare_origin _ _ (fun t => 1/(1+t) - derivative (1/(1+t))/(1+t)^2)
    (fun t => phiSlope t/(1+t)) (fun _ h => large_deriv h) (fun _ h => phi_deriv h) ?_ ?_ hx)
  · norm_num [large,correction,primitive,phi_zero]
  intro t ht
  unfold phiSlope
  field_simp
  linarith only [derivative_bound ht]

/-- The gain bound (Section 3) for every radius, using the integral
representation in Section 2 and rational bounds throughout. -/
theorem scalar_gain {x : ℝ} (hx : 0 ≤ x) :
    log (1+radius x^2/2) ≤ 4*(phi x - cost x) := by
  rcases le_total x (1/2) with h|h
  · linarith only [small_gain hx h,phi_small hx]
  · linarith only [large_gain h,phi_large hx]

end Panels
end Lieb
