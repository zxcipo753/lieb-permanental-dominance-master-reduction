module

public import LiebMasterReductionLean.TransitionRoot

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
open Resolvent Panels Axis
variable {d : ℕ} {X : Columns d} {a L r c : ℝ} (P : Trial d)

theorem product_site (hu : ∀ i, (Xᴴ*X) i i = 1) (ha : 0 < a) (hl : 0 < L) (hr : 0 ≤ r)
    (hf : Below ((1+2*a*L+2*a^2)⁻¹ • ∏ i, linearTerm (a*L) X i) (normalized X))
    (hb : c ≤ (∑ i, (C (a*L*(1+eval P.T X i)) - r * J (eval P.T X i))) -
      log (1+2*a*L+2*a^2)) :
    P.LocalBound (normalized X) ((r:ℂ) • (X*Xᴴ)) c := by
  let n := 1+2*a*L+2*a^2
  let f := ∏ i, linearTerm (a*L) X i
  have hn : 0 < n := by unfold n; positivity
  have h₁ (z) : 0 < f z := by
    unfold f
    rw [Finset.prod_apply]
    exact Finset.prod_pos fun i _ => linear_pos (mul_pos ha hl) i z
  refine ⟨n⁻¹ • f,(∑ i, C (a*L*(1+eval P.T X i))) - log n,
    Replacement.polynomial hf,fun z => mul_pos (inv_pos.mpr hn) (h₁ z),?_,?_⟩
  · refine ((P.linear_product hu (mul_pos ha hl)).sub (Mean.const _)).change ?_ rfl
    intro z
    rw [Pi.smul_apply,smul_eq_mul,Real.log_mul (inv_ne_zero hn.ne') (h₁ _).ne',Real.log_inv]
    change log (f _) - log n = _
    ring
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hb
  unfold n
  linarith only [hb,P.charge_le hu hr]

end PairCov.Trial

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairCov.Trial PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d) {x : Index b}

def regular (s : Index b → ℝ) (x : Index b) :=
  (Z.basis x).Admissible (k (s x)*(1+s x)/2) (L A x)

theorem regular_le (h : Z.regular s x) {a : ℝ}
    (ha : 0 < a) (hb : a ≤ k (s x)*(1+s x)/2) :
    (Z.basis x).Admissible a (L A x) := by
  intro i hi
  apply le_of_mul_le_mul_left _ (ha.trans_le hb)
  linarith only [mul_le_mul_of_nonneg_left (h i hi) ha.le,
    mul_le_mul_of_nonneg_right hb ((Z.basis x).nn i)]

theorem product_good (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (P : Trial d) (he : P.T = Z.total s) (hx : 0.1 < s x) (ht : s x < 0.86)
    (hf : Z.regular s x) (hg : Transition.Good (L A x) (s x)) :
    P.LocalBound (Z.weight x) (Z.T s x) (B (s x)) := by
  have hl := (L_range hp hu x).1
  have hl' : 0 < L A x := by linarith
  have hs : 0 < s x := by linarith
  have hk := k_pos hs
  obtain ⟨a,ha,hb,hc⟩ := Transition.good_root hg hl hs (Z.increment_pos hp hu h hx)
    (Z.signal_mid hp hu h hx (by linarith))
  have hn : 0 < ((Z.cols x)ᴴ * Z.cols x).permanent.re := by
    rw [Z.gram_price]; exact p_pos hp hu _
  have hQ := (Z.basis x).product_below (X:=Z.cols x) (Z.gram_diag hu x) hn
    (Z.frame x) (Z.normal_eq x) (by rw [Z.gram_price]; exact L_price hp hu x)
    ha (Z.regular_le hf ha hb)
  rw [Z.T_large hx]
  refine P.product_site (Z.gram_diag hu x) ha hl' (by positivity) hQ ?_
  rw [he]
  exact hc

end Duo.Axes
end Lieb
