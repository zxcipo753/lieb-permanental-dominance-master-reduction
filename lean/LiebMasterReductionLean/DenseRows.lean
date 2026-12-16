module

public import LiebMasterReductionLean.ScaledEdges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Route
open Nested Real Panels
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem variance_min (hu : ∀ r, A r r = 1) (h : Shape A L) (i : Fin b) (k : Fin 4) :
    scale L i ≤ var A (scale L) i k := by
  rw [var_eq]
  refine (le_mul_of_one_le_left (scale_pos h i).le (Five.unit_energy hu i k)).trans ?_
  exact Finset.single_le_sum (f := fun j => rowEnergy (block A i j) k * scale L j)
    (fun j _ => mul_nonneg (energy_nonneg _ _) (scale_pos h j).le) (Finset.mem_univ i)

theorem log_row (hu : ∀ r, A r r = 1) (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j)
    (he : ∀ i j, i ≠ j → L i j ≤ √(L i i * L j j)) (i : Fin b) :
    log (L i i) + (log (1+radius (edges L) i ^2)/2 + rebate (signal (edges L) i)) ≤
      ∑ k, (phi (var A (scale L) i k) - scale L i * J (var A (scale L) i k)) := by
  obtain ⟨hr,hs,ht⟩ := radius_bounds (edges_nn hn) (edges_le h he) i
  have hv := variances h hn (c:=fun _ => 1) (fun _ => zero_le_one) i
  simp only [mul_one,load_eq h hn,Finset.sum_add_distrib,Fintype.sum_ite_eq] at hv
  have hc : 2 + signal (edges L) i ≤
      scale L i + (threshold (scale L i) + ∑ j, √(edges L i j)) := by
    rw [← add_assoc]
    exact add_le_add (threshold_sum h i) le_rfl
  have hx := hr.trans hs
  have hg := packet_gain (h.lo i) (h.hi i) (variance_min hu h i) hx
    ((pow_le_pow_left₀ (by positivity) hc 4).trans hv)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
  norm_num only [Nat.cast_ofNat] at hg
  rw [scale_log h i] at hg
  obtain ⟨ha,hb⟩ := alpha_bounds (h.lo i) (h.hi i)
  linarith only [hg,row_cost hr hs ht ha hb]

theorem price_product (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j) :
    L.permanent ≤ (∏ i, L i i) * ∏ i, √(1+radius (edges L) i^2) := by
  have hm (i j) : 0 ≤ (1+edges L) i j := by
    rw [Matrix.add_apply,Matrix.one_apply]
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (edges_nn hn _ _)
  have hd (i) : (1+edges L) i i = 1 := by simp [edges_diag]
  have ht (i) : Reveal.moving (1+edges L) i = radius (edges L) i := by
    rw [Reveal.moving,radius,← Finset.add_sum_erase _ _ (Finset.mem_univ i),edges_diag,zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Matrix.add_apply,one_apply_ne (Finset.mem_erase.mp hj).1.symm,zero_add]
  rw [scaled_perm h]
  have hh := Reveal.product_bound hm
  simp only [hd,one_pow,ht] at hh
  exact mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg fun i _ => hn i i)

/-- The first cut under an aggregate row condition. At least three
quarters of rows with square-root sum at least 0.95 suffice. -/
theorem dense_rows (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Shape A L)
    (hn : ∀ i j, 0 ≤ L i j) (he : ∀ i j, i ≠ j → L i j ≤ √(L i i * L j j))
    (hr : 0 ≤ ∑ i, rebate (signal (edges L) i)) : (L.permanent : ℂ) ≤ A.permanent := by
  have hg := covariance_of_tilt gaussian_tilt _ A hp hu (fun r => scale L r.1)
    (fun r => (scale_pos h r.1).le)
  rw [Fintype.sum_prod_type] at hg
  have hm := (Finset.sum_le_sum (s:=Finset.univ) fun i _ => log_row hu h hn he i).trans hg
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hm
  have hd (i) := zero_lt_one.trans_le (h.lower i)
  have hx := Finset.prod_pos (s:=Finset.univ) fun i _ => hd i
  have hy := Finset.prod_pos (s:=Finset.univ) (f:=fun i => √(1+radius (edges L) i ^ 2))
    (fun _ _ => by positivity)
  refine (cast_mono ((price_product h hn).trans ?_)).trans (real_cast (permanent_nonneg hp)).le
  apply (Real.log_le_log_iff (mul_pos hx hy) (Balance.unit_positive hp hu)).mp
  rw [Real.log_mul hx.ne' hy.ne', Real.log_prod (fun i _ => (hd i).ne'),
    Real.log_prod (fun _ _ => by positivity)]
  simp_rw [Real.log_sqrt (by positivity : 0 ≤ 1+radius (edges L) _ ^ 2)]
  linarith only [hm,hr]

end Route
end Lieb
