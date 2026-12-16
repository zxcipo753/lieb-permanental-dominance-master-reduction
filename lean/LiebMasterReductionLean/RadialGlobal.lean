module

public import LiebMasterReductionLean.RadialLine

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Radial
open Real Panels
variable {s L p : ℝ} {v : Fin 2 → ℝ}

theorem mid (hl : 1 ≤ L) (hu : L ≤ 1.415) (hs : 0.86 ≤ s) (ht : s ≤ 14)
    (hp : L^2*p = 2) (hv : ∀ i, 0 < v i)
    (hg : signal L s ^ 2 ≤ ∏ i, L*(1+v i)) :
    PairScale.B s ≤ (∑ i, (phi (v i) - 1.7*L/2*J (v i))) - log p := by
  let x := 1.7*(1+s)/L
  have hL : 0 < L := by linarith
  have hx : 2 ≤ x := (le_div_iff₀ hL).mpr (by linarith)
  have hx' : 0 < x := by linarith
  have hG := signal_pos hl hs
  have he : L*(1+x) = signal L s := by
    unfold x signal
    rw [mul_add,mul_one,mul_div_cancel₀ _ hL.ne']
  have hh : (1+x)^2 ≤ ∏ i, (1+v i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← he,mul_pow] at hg
    exact le_of_mul_le_mul_left hg (by positivity)
  have hr : 0 ≤ 1.7*L/2 := by positivity
  have hh' := product_line hx' hv hr (high_slope hx hr (by linarith)) hh
  have hlog : 2*log L + log p = log 2 := by
    have hp' : p ≠ 0 := fun h => by rw [h,mul_zero] at hp; norm_num at hp
    have h := congrArg log hp
    rw [Real.log_mul (by positivity) hp',Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have he' : log (signal L s) = log L + log (1+x) := by
    rw [← he,Real.log_mul hL.ne' (by positivity)]
  have ht' : L/signal L s = 1/(1+x) := by rw [← he]; field_simp
  have hf := on_grid hl hu hs ht
  rw [floor,he',ht'] at hf
  have hg' := phi_large hx'.le
  unfold floorLarge at hg'
  change PairScale.B s ≤ _ - _ * J x at hf
  linarith only [hf,hg',hh',hlog]

theorem tail_price (hs : 14 ≤ s) : PairScale.B s ≤ log s - 0.35 := by
  have hn : 0 < s := by linarith
  have h₁ : log 0.487 ≤ -0.7 := by
    rw [← neg_le_neg_iff,← Real.log_inv]
    apply log_lo 1.02273 <;> norm_num [cubicLog]
  have h₂ : 1+PairScale.phi s^2 ≤ 0.487*s^2 := by
    nlinarith [phi_sq (show 1 ≤ s by linarith)]
  have h₃ := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h₃
  norm_num only [Nat.cast_ofNat] at h₃
  unfold PairScale.B
  linarith

theorem tail_constant (hl : 1 ≤ L) (hu : L ≤ 1.415) :
    1.156 + 1.7*L - 0.35 ≤ log (8.16*(L+1.7)) := by
  have ht : 0 < 8.16*(L+1.7) := by linarith
  have h : 3.23 ≤ log 25.4184 := by
    apply log_lo 1.10639 <;> norm_num [cubicLog]
  apply le_of_mul_le_mul_right _ ht
  refine le_trans ?_ (log_line ht (by norm_num) h)
  nlinarith

theorem tail (hl : 1 ≤ L) (hu : L ≤ 1.415) (hs : 14 ≤ s)
    (hp : L^2*p = 2) (hv : ∀ i, 0 ≤ v i)
    (hg : 9.6*(L+1.7)*(1.7*s) ≤ ∏ i, L*(1+v i)) :
    PairScale.B s ≤ (∑ i, (phi (v i) - 1.7*L/2*J (v i))) - log p := by
  have hL : 0 < L := by linarith
  have hs' : 0 < s := by linarith
  have hp' : 0 < p := pos_of_mul_pos_right (hp.symm ▸ (by norm_num : (0:ℝ)<2)) (sq_nonneg _)
  have h₁ : s*(8.16*(L+1.7))*p ≤ ∏ i, (1+v i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hg
    apply le_of_mul_le_mul_left _ (pow_pos hL 2)
    linarith only [hg,congrArg (s*(8.16*(L+1.7)) * ·) hp]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_prod (fun i _ => by have := hv i; positivity),
    Real.log_mul (by positivity) hp'.ne',Real.log_mul hs'.ne' (by positivity)] at h₂
  have h₃ (i) : log (1+v i) - 0.578 - 1.7*L/2 ≤ phi (v i) - 1.7*L/2*J (v i) :=
    sub_le_sub (phi_floor (hv i))
      (mul_le_of_le_one_right (by positivity) (PairCov.J_cap (hv i)))
  rw [Fin.sum_univ_two] at h₂ ⊢
  linarith only [h₂,h₃ 0,h₃ 1,tail_constant hl hu,tail_price hs]

end Radial
end Lieb
