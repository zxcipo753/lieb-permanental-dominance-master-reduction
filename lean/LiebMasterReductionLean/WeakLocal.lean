module

public import LiebMasterReductionLean.WeakCharge

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace WeakAxis.Split
open Real PairScale PairAxes PairCov PairCov.Trial Tilt Fock Axis _root_.Lieb.Affine
variable {n : ℕ} {S : Spectrum n} {s L : ℝ}
variable (R : Split S s L)


open Resolvent
variable (Q : Trial n) {X : Columns n} {M : Square n} {r : ℝ}

theorem witness (hL : 0 < L) (hu : ∀ i, (Xᴴ*X) i i = 1)
    (hp : 0 < (Xᴴ*X).permanent.re) (hf : S.matrix S.f = F X)
    (h : S.matrix S.f = ((L/2:ℝ):ℂ) • (X*Xᴴ))
    (he : L^2 * (Xᴴ*X).permanent.re = 2)
    (ht : Q.T = ((k s:ℝ):ℂ) • S.matrix S.f + M)
    (hb : r + penalty s R.c R.d (R.U M) (R.V M) ≤
       ∑ i, C (coeff s*L*(1+eval Q.T X i))) :
    Q.LocalBound (normalized X) (((k s:ℝ):ℂ) • S.matrix S.f) r := by
  have hn := R.norm_pos
  have h₁ := R.actual_mean Q hL hu hp h he
  obtain ⟨ha,hc⟩ := R.amounts Q ht
  rw [ha,hc] at h₁
  have h₂ := R.cost Q ht
  let q := R.numerator X R.b
  have hq (z) : 0 < q z := zero_lt_one.trans_le (R.numerator_one R.bp.le hp z)
  refine ⟨R.normPrice⁻¹ • q,Q.result q-log R.normPrice,
    Replacement.polynomial (R.below hu hp hf),fun z => mul_pos (inv_pos.mpr hn) (hq z),?_,?_⟩
  · refine ((R.numerator_log Q hp).sub (Mean.const _)).change ?_ rfl
    intro z
    rw [Pi.smul_apply,smul_eq_mul,Real.log_mul (inv_ne_zero hn.ne') (hq _).ne',Real.log_inv]
    change log (q _) - log R.normPrice = _
    ring
  unfold penalty at hb
  change r + (log R.normPrice + _ + _ + loss _ R.b _ _) ≤ _ at hb
  unfold q
  linarith only [hb,h₁,h₂]

end WeakAxis.Split

namespace Duo.Axes
open Real PairCov PairCov.Trial PairAxes PairScale WeakAxis Resolvent
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ} {x : Index b}
variable (Z : Axes A d) (R : Z.Receiver s x)

theorem weak_roots (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (hx : 0.1 < s x) :
    WeakAxis.P (2*coeff (s x)*(L A x+k (s x)+Z.avg s x))
        (coeff (s x)^2 * Z.signalSq (Z.total s) x) =
      ∑ i, C (coeff (s x)*L A x*(1+eval (Z.total s) (Z.cols x) i)) := by
  have hs := coeff_pos (by linarith : 0 < s x)
  have hl := (L_range hp hu x).1
  have hl' : 0 < L A x := by linarith
  have ht := Z.increment_pos hp hu h hx
  have hv (i) : 0 < coeff (s x)*L A x*(1+eval (Z.total s) (Z.cols x) i) := by
    have := ht i
    positivity
  rw [Fin.sum_univ_two,← P_roots (hv 0) (hv 1),signalSq,Fin.prod_univ_two,avg]
  congr 1
  · linarith only [congrArg (coeff (s x)*·) (Z.received_eq hp hu hx 0),
      congrArg (coeff (s x)*·) (Z.received_eq hp hu hx 1)]
  ring

theorem T_decomposition (hx : 0.1 < s x) :
    Z.total s = ((k (s x):ℝ):ℂ) • (Z.basis x).matrix (Z.basis x).f + Z.others s x := by
  have he : Z.T s x = ((k (s x):ℝ):ℂ) • (Z.basis x).matrix (Z.basis x).f := by
    rw [T,ite_eq_right hx.not_ge,normal]
  rw [others,← he,add_sub_cancel]

theorem corrected_site (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (hx : 0.1 < s x) (Q : Trial d) (he : Q.T = Z.total s)
    (hb : B (s x)+penalty (s x) R.c R.d (R.U (Z.others s x)) (R.V (Z.others s x)) ≤
      WeakAxis.P (2*coeff (s x)*(L A x+k (s x)+Z.avg s x))
        (coeff (s x)^2 * Z.signalSq (Z.total s) x)) :
    Q.LocalBound (Z.weight x) (Z.T s x) (B (s x)) := by
  have hn : 0 < ((Z.cols x)ᴴ * Z.cols x).permanent.re := by
    rw [Z.gram_price]; exact p_pos hp hu _
  rw [T,ite_eq_right hx.not_ge,normal]
  refine R.witness Q (zero_lt_one.trans_le (L_range hp hu x).1) (Z.gram_diag hu x) hn (Z.frame x)
    (Z.normal_eq x) (by rw [Z.gram_price]; exact L_price hp hu x)
    (he.trans (Z.T_decomposition hx)) ?_
  rw [he,← Z.weak_roots hp hu h hx]
  exact hb

end Duo.Axes
end Lieb
