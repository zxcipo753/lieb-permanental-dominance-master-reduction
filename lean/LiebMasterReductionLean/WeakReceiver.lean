module

public import LiebMasterReductionLean.WeakNumerator

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Duo.Axes
open Real Tilt _root_.Lieb.Affine Fock PairAxes PairCov PairScale
variable {b d : ℕ} {A : Pack 4 b} {s : Index b → ℝ}
variable (Z : Axes A d)

open Trial
variable {x y : Index b}

abbrev Receiver (s : Index b → ℝ) (x : Index b) :=
  WeakAxis.Split (Z.basis x) (s x) (L A x)


theorem receiver_exists (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hx : 0.1 < s x) (ht : s x < 0.86) (hf : ¬ Z.regular s x) :
    Nonempty (Z.Receiver s x) :=
  WeakAxis.split_exists hx.le ht.le (L_range hp hu x).1
    ((Z.basis x).column_mass (X:=Z.cols x) (Z.gram_diag hu x) (Z.normal_eq x)) hf

variable (R : Z.Receiver s x)

theorem weak_minor (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    minorAxis A x = R.d := by
  let ρ := ‖block (split A) (label x) (label x) 0 1‖
  have hr : 0 ≤ ρ := norm_nonneg _
  have hh : p A x = 1 + ρ^2 := p_formula hp hu x
  have hl := (L_range hp hu x).1
  have hl' : 0 < L A x := by linarith
  have he : R.c+R.d = L A x := R.total
  have ht := L_price hp hu x
  rw [hh] at ht
  have h₀ : 0 ≤ R.c-R.d := by
    linarith [show 0.5 ≤ R.c from R.major,show R.d ≤ 0.35 from R.params.cap]
  have he' : R.c-R.d = L A x*ρ := by
    apply (sq_eq_sq₀ h₀ (mul_nonneg hl'.le hr)).mp
    linarith only [ht,R.unit,congrArg (fun u : ℝ => u^2) he]
  have hd : minorAxis A x = L A x*(1-ρ)/2 := by
    unfold minorAxis L ρ
    ring
  linarith only [he',hd,he]

theorem psi_minor (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (y : Index b) :
    psi A x y ≤ WeakAxis.price R.d (w A x y) := by
  have he : WeakAxis.D R.d (w A x y) ≤ D A x y := by
    rw [← Z.weak_minor R hp hu,D,WeakAxis.D]
    gcongr
    exact min_le_left _ _
  rw [psi,WeakAxis.price]
  split
  · exact div_nonneg (sq_nonneg _) (WeakAxis.T_pos _ _).le
  exact div_le_div_of_nonneg_left (sq_nonneg _) (WeakAxis.T_pos _ _)
    (rpow_le_rpow (by unfold WeakAxis.D; positivity) he (by norm_num))

def avg (s : Index b → ℝ) (x : Index b) :=
  (Z.received s x 0+Z.received s x 1)/2

theorem weak_signal (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (hx : 0.1 < s x) :
    let K := k (s x)*WeakAxis.H (s x) R.d
    let N := L A x+k (s x)
    K ≤ Z.avg s x ∧ (N+K)^2+1.82*N*(Z.avg s x-K) ≤ Z.signalSq (Z.total s) x := by
  have ht (y : Index b) := R.params.transfer (w_nn A x y) (Z.psi_minor R hp hu y) (h.radius x y)
  obtain ⟨hz,he,hg⟩ := Z.all_senders hp hu h R.params.pos R.params.H_pos ht
  rw [Z.signal_eq hp hu hx]
  exact R.params.combined (L_range hp hu x).1 he hz hg

end Duo.Axes
end Lieb
