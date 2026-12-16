module

public import LiebMasterReductionLean.WeakClipped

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
variable {x y : Index b} (R : Z.Receiver s x)


theorem T_minor (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (y : Index b) :
    WeakAxis.T R.d (w A x y) ≤ D A x y ^ (1/3:ℝ) := by
  have he : WeakAxis.D R.d (w A x y) ≤ D A x y := by
    rw [← Z.weak_minor R hp hu,D,WeakAxis.D]
    gcongr
    exact min_le_left _ _
  exact rpow_le_rpow (by unfold WeakAxis.D; positivity) he (by norm_num)

theorem weak_edge (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (e : x ≠ y) :
    psi A x y*k (s y)*(WeakAxis.H (s x) R.d-WeakAxis.beta (s x) R.d*R.d) ≤
      R.net (Z.T s y)*phi (s x) := by
  have hh := Z.T_minor R hp hu y
  have hc : psi A x y ≤ phi (s x) := h.radius x y
  rw [psi,ite_eq_right e] at hc
  rw [psi,ite_eq_right e,T]
  have hn := h.nonneg y
  split
  next hy =>
    rw [R.net_scale,clipped,k_small hy]
    rcases hn.eq_or_lt with hz|hz
    · simp [← hz]
    have ht := R.clipped (Z.basis y) hz hy (w_nn _ _ _) (Z.dot x y) hh hc
    linarith only [mul_le_mul_of_nonneg_left ht hn]
  rw [R.net_scale,normal]
  have ht := R.full (Z.basis y) (w_nn _ _ _) (Z.dot x y) hh hc
  linarith only [mul_le_mul_of_nonneg_left ht (k_nonneg hn)]

def others (s : Index b → ℝ) (x : Index b) := Z.total s - Z.T s x

theorem others_sum (s : Index b → ℝ) (x : Index b) :
    Z.others s x = ∑ y ∈ Finset.univ.erase x, Z.T s y := by
  rw [others,total,Finset.sum_erase_eq_sub (Finset.mem_univ x)]

theorem weak_net (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) :
    k (s x)*(WeakAxis.H (s x) R.d-WeakAxis.beta (s x) R.d*R.d) ≤ R.net (Z.others s x) := by
  have he := h.fixed x
  change k (s x)*phi (s x) = ∑ y, psi A x y*k (s y) at he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
    show psi A x x = 0 by simp [psi],zero_mul,add_zero] at he
  have hf := Finset.sum_le_sum (s:=Finset.univ.erase x) fun y hy =>
    Z.weak_edge R hp hu h (Ne.symm (Finset.mem_erase.mp hy).1)
  rw [← Finset.sum_mul,← Finset.sum_mul,← he,mul_right_comm] at hf
  rw [others_sum,R.net_sum]
  exact le_of_mul_le_mul_right hf (phi_pos R.params.pos)

theorem avg_load :
    Z.avg s x = R.U (Z.others s x) + R.V (Z.others s x) := by
  rw [← R.total_load,others_sum,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  unfold avg received
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => Z.load_mean s x y

theorem incoming_bounds (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (hx : 0.1 < s x) :
    let K := k (s x)*WeakAxis.H (s x) R.d
    let N := L A x+k (s x)
    let u := R.U (Z.others s x)
    let v := R.V (Z.others s x)
    let t := u+v
    let r := t-K
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r ∧ v ≤ min t (k (s x)*R.d+r/WeakAxis.beta (s x) R.d) ∧
      (N+K)^2+1.82*N*r ≤ Z.signalSq (Z.total s) x := by
  have h₁ := R.U_nn (Z.incoming_psd h x)
  have h₂ := R.V_nn (Z.incoming_psd h x)
  have h₃ := Z.weak_net R hp hu h
  have h₄ := Z.weak_signal R hp hu h hx
  rw [Z.avg_load R] at h₄
  refine ⟨h₁,h₂,sub_nonneg.mpr h₄.1,le_min (le_add_of_nonneg_left h₁) ?_,h₄.2⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ R.params.beta_pos]
  unfold WeakAxis.Split.net at h₃
  linarith only [h₃]

end Duo.Axes
end Lieb
