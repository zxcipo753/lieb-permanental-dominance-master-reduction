module

public import LiebMasterReductionLean.QuarticProduct
public import LiebMasterReductionLean.DuoExtremes

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Transition
open Real Resolvent Panels PairScale
variable {a L s k x y r : ℝ} {v : Fin 2 → ℝ}

/-- The coefficient chosen by the scalar estimates may be smaller than
the default value. This allows a fixed numerator on each closed interval. -/
def Good (L s : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ PairScale.k s * (1+s)/2 ∧
    PairScale.k s * L/2 ≤ 2*(1-I (a*(L+PairScale.k s*(1+s)))) ∧
    B s ≤ 2*C (a*(L+PairScale.k s*(1+s))) - log (1+2*a*L+2*a^2) -
      PairScale.k s*L*J (PairScale.k s*(1+s)/L)

theorem root_line (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) :
    C (a*(1+x)) - r*J x +
    (1-I (a*(1+x))-r*jSlope x)*(log (1+y) - log (1+x)) ≤
      C (a*(1+y)) - r*J y := by
  have h₁ := C_support (by positivity : 0 < a*(1+x)) (by positivity : 0 < a*(1+y))
  rw [Real.log_mul ha.ne' (by positivity),Real.log_mul ha.ne' (by positivity)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (supportJ hx hy) hr
  unfold remainderJ at h₂
  linarith only [h₁,h₂]

theorem product_floor (ha : 0 < a) (hx : 0 < x) (hv : ∀ i, 0 < v i) (hr : 0 ≤ r)
    (hs : r ≤ 2*(1-I (a*(1+x)))) (hg : (1+x)^2 ≤ ∏ i, (1+v i)) :
    2*C (a*(1+x)) - 2*r*J x ≤ ∑ i, (C (a*(1+v i)) - r*J (v i)) := by
  have hs' : 0 ≤ 1-I (a*(1+x))-r*jSlope x := by
    linarith only [hs,mul_le_mul_of_nonneg_left (jSlope_le hx) hr]
  rw [Fin.prod_univ_two] at hg
  have h₀ := hv 0
  have h₁ := hv 1
  have h := log_le_log (by positivity) hg
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [Fin.sum_univ_two]
  linarith only [root_line ha hx h₀ hr,root_line ha hx h₁ hr,
    mul_le_mul_of_nonneg_left h hs']

theorem good_root (h : Good L s) (hl : 1 ≤ L) (hs : 0 < s) (hv : ∀ i, 0 < v i)
    (hg : (L+PairScale.k s+PairScale.k s*s)^2 ≤ ∏ i, L*(1+v i)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ PairScale.k s*(1+s)/2 ∧
      B s ≤ (∑ i, (C (a*L*(1+v i)) - PairScale.k s*L/2*J (v i))) - log (1+2*a*L+2*a^2) := by
  obtain ⟨a,ha,hb,hs',hh⟩ := h
  refine ⟨a,ha,hb,?_⟩
  have hp : 0 < L := by linarith
  have hk := k_pos hs
  let t := PairScale.k s*(1+s)/L
  have ht : 0 < t := by unfold t; positivity
  have he : L*(1+t) = L+PairScale.k s*(1+s) := by
    unfold t
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  have hh' : (1+t)^2 ≤ ∏ i, (1+v i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      show L+PairScale.k s+PairScale.k s*s = L*(1+t) by rw [he]; ring,mul_pow] at hg
    exact le_of_mul_le_mul_left hg (by positivity)
  have hu := product_floor (a:=a*L) (by positivity) ht hv (r:=PairScale.k s*L/2)
    (by positivity) (by rw [mul_assoc a L,he]; exact hs') hh'
  rw [mul_assoc a L,he] at hu
  unfold t at hu
  linarith only [hu,hh]

theorem C_chord {l u c b : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hh : l ≤ x) (ht : x ≤ u)
    (h₁ : c+b*l ≤ C (a*l)) (h₂ : c+b*u ≤ C (a*u)) :
    c+b*x ≤ C (a*x) := by
  rcases (hh.trans ht).eq_or_lt with h|h
  · rwa [le_antisymm (ht.trans_eq h.symm) hh]
  have hx := hl.trans_le hh
  have hu := hx.trans_le ht
  have h₃ := h₁.trans (C_tangent (by positivity : 0 < a*x) (by positivity))
  have h₄ := h₂.trans (C_tangent (by positivity : 0 < a*x) (by positivity))
  rw [div_eq_mul_inv] at h₃ h₄
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hh)]

end Transition
end Lieb
