module

public import LiebMasterReductionLean.IncomingConstants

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

theorem psi_base (A : Pack 4 b) (x y : Index b) :
    psi A x y ≤ w A x y ^ 2 / (1+2*w A x y^2)^(1/3:ℝ) := by
  rw [psi]
  split
  · positivity
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (rpow_le_rpow (by positivity) (D_ge _ _ _) (by norm_num))

theorem budget_transfer (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (h : Balanced A s) (x y : Index b) :
    psi A x y * s x ≤ w A x y * phi (s x) :=
  transfer (h.nonneg x) (w_nn _ _ _) (w_le hp hu _ _) (h.radius x y) (psi_base A x y)

def share (A : Pack 4 b) (s : Index b → ℝ) (x y : Index b) (H : ℝ) :=
  psi A x y * k (s y) * H / phi (s x)

def masked (A : Pack 4 b) (s : Index b → ℝ) (x y : Index b) (H : ℝ) :=
  if s y ≤ 0.1 then share A s x y H else 0

theorem share_nn (h : Balanced A s) (x y : Index b) {H : ℝ} (hh : 0 ≤ H) :
    0 ≤ share A s x y H :=
  div_nonneg (mul_nonneg (mul_nonneg (psi_nn _ _ _) (k_nonneg (h.nonneg _))) hh)
    (phi_nn (h.nonneg x))

theorem masked_nn (h : Balanced A s) (x y : Index b) {H : ℝ} (hh : 0 ≤ H) :
    0 ≤ masked A s x y H := by
  unfold masked
  split
  · exact share_nn h x y hh
  exact le_rfl

theorem share_sum (h : Balanced A s) (hx : 0 < s x) (H : ℝ) :
    ∑ y ∈ Finset.univ.erase x, share A s x y H = k (s x)*H := by
  have he := h.fixed x
  change k (s x)*phi (s x) = ∑ j, psi A x j * k (s j) at he
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),show psi A x x = 0 by simp [psi],
    zero_mul,add_zero] at he
  rw [show (fun y => share A s x y H) = fun y => psi A x y*k (s y)*H/phi (s x) from rfl,
    ← Finset.sum_div,← Finset.sum_mul,← he,mul_right_comm,mul_div_cancel_right₀ _ (phi_pos hx).ne']

theorem sender_bounds (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s)
    (hx : 0 < s x) (e : x ≠ y) {H : ℝ} (hh : 0 < H)
    (hb : psi A x y * H ≤ w A x y * phi (s x)) :
    let u := share A s x y H
    let z := masked A s x y H
    let a := Z.load s x y 0
    let b := Z.load s x y 1
    u + (85/6 * phi (s x) / H - 1)*z ≤ (a+b)/2 ∧
    0 ≤ u-z ∧ (u-z)^2 ≤ a*b := by
  dsimp only [masked]
  have h₀ := share_nn h x y hh.le
  have h₁ := Z.load_nn hp hu h x y 0
  have h₂ := Z.load_nn hp hu h x y 1
  have ht := phi_pos hx
  split
  next hy =>
    rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    refine ⟨?_,le_rfl,mul_nonneg h₁ h₂⟩
    refine le_trans (le_of_eq ?_) (Z.load_small hp hu h e hy)
    unfold share
    field_simp
    ring
  next hy =>
    rw [mul_zero,add_zero,sub_zero]
    have he : share A s x y H ≤ k (s y)*w A x y := by
      rw [share,div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_left hb (k_nonneg (h.nonneg y))]
    have hg := (pow_le_pow_left₀ h₀ he 2).trans (Z.load_product hp hu x (lt_of_not_ge hy))
    refine ⟨le_of_sq_le_sq ?_ (by positivity),h₀,hg⟩
    linarith only [hg,sq_nonneg (Z.load s x y 0 - Z.load s x y 1)]

end Duo.Axes
end Lieb
