module

public import LiebMasterReductionLean.TransitionLog
public import LiebMasterReductionLean.LoadSlope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {L s k a b c e f m o p q r u v w l h g x t j : ℝ}

def radial (L k x : ℝ) :=
  2*(log x-0.578+correction (L/x)) - log 2 - k*L*J ((x-L)/L)

theorem signal_bound (hp : 0 ≤ l) (hl : l ≤ L) (hu : 2*L ≤ x)
    (ht : 0 < t) (hh : x ≤ h) (hx : t ≤ x)
    (ha : 0 ≤ a) (hg : 0 < g) (h₁ : m+j*t ≤ log t) (h₂ : m+j*h ≤ log h)
    (hb : b ≤ j-der a*l/g^2)
    (hc : 2*(0.578-intercept a-der a*l*(2/g-1/h))+0.69315 ≤ c)
    (hw : -2*der a/h ≤ w) :
    2*(m+b*x)-c-w*L ≤ 2*(log x-0.578+correction (L/x)) - log 2 := by
  have hz := ht.trans_le hx
  have hL := hp.trans hl
  have h₃ := log_chord ht hx hh h₁ h₂
  have h₄ := correction_line ha (div_nonneg hL hz.le)
    ((div_le_iff₀ hz).mpr (by linarith))
  have h₅ := ratio_line hp hl hz hh hg
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ der a by unfold der; positivity)
  simp only [div_eq_mul_inv] at h₄ h₆ hb hc hw ⊢
  linarith only [h₃,h₄,h₆,hc,Radial.two_log,mul_le_mul_of_nonneg_right hw hL,
    mul_le_mul_of_nonneg_right hb hz.le]

theorem radial_margin (hl : 0 < L) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hg : 2*(m+b*(L+k*(1+s)))-c-w*L ≤
      2*(log (L+k*(1+s))-0.578+correction (L/(L+k*(1+s))))-log 2)
    (hj : ∀ x, 0 ≤ x → J x ≤ e+r*x) (hb : B s ≤ o+f*s^4)
    (hm : 0 ≤ margin m b c w e r o f L s k) :
    B s ≤ radial L k (L+k*(1+s)) := by
  have hJ := mul_le_mul_of_nonneg_left (hj (k*(1+s)/L) (by positivity)) hl.le
  rw [mul_add L e,mul_left_comm L r,mul_div_cancel₀ _ hl.ne'] at hJ
  rw [radial,add_sub_cancel_left]
  unfold margin at hm
  linarith only [hb,hg,hm,mul_le_mul_of_nonneg_left hJ hk]

theorem radial_sum {V : Fin 2 → ℝ} (hl : 1 ≤ L) (hu : L ≤ 1.415)
    (hk : 0 ≤ k) (ht : k ≤ 1.7) (hp : L^2*p = 2) (hv : ∀ i, 0 < V i)
    (hx : 2*L ≤ x) (hg : x^2 ≤ ∏ i, L*(1+V i)) :
    radial L k x ≤ (∑ i, (Panels.phi (V i) - k*L/2*J (V i))) - log p := by
  let y := (x-L)/L
  have hL : 0 < L := by linarith
  have hy : 1 ≤ y := (le_div_iff₀ hL).mpr (by linarith)
  have hy' : 0 < y := by linarith
  have he : L*(1+y) = x := by
    unfold y
    rw [mul_add,mul_one,mul_div_cancel₀ _ hL.ne']; ring
  have hh : (1+y)^2 ≤ ∏ i, (1+V i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← he,
      mul_pow] at hg
    exact le_of_mul_le_mul_left hg (by positivity)
  have hr : 0 ≤ k*L/2 := by positivity
  have hd : k*L/2*jSlope y ≤ phiSlope y := by
    refine (mul_le_mul_of_nonneg_left (Quartet.large_slope hy) hr).trans
      (le_trans (b:=1/2) ?_ (le_trans ?_ (phiSlope_lower hy'.le)))
    · nlinarith [mul_le_mul ht hu hL.le (by norm_num)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hh' := Radial.product_line hy' hv hr hd hh
  have hlog : 2*log L + log p = log 2 := by
    have hp' : p ≠ 0 := fun h => by rw [h,mul_zero] at hp; norm_num at hp
    have h := congrArg log hp
    rw [Real.log_mul (by positivity) hp',Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have he' : log x = log L + log (1+y) := by rw [← he,Real.log_mul hL.ne' (by positivity)]
  have ht' : L/x = 1/(1+y) := by rw [← he]; field_simp
  rw [radial,he',ht']
  have hf := phi_large hy'.le
  unfold floorLarge at hf
  change _ - _ - k*L*J y ≤ _
  linarith only [hf,hh',hlog]

end Transition
end Lieb
