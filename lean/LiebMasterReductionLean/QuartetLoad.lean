module

public import LiebMasterReductionLean.LoadSlope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

open Real Panels

def excess (e : Edges) : Fin 4 → ℝ :=
  ![N e.p+N e.q+N e.r, N e.p+N e.b+N e.c,
    N e.q+N e.a+N e.c, N e.r+N e.a+N e.b]

def load (G : Square 4) := (∏ r, rowEnergy G r)^(1/4:ℝ)

theorem excess_nonneg (e : Edges) (i : Fin 4) : 0 ≤ excess e i := by
  fin_cases i <;> norm_num [excess,N] <;> positivity

theorem load_excess (e : Edges) :
    load (corr e) = (∏ i, (1+excess e i))^(1/4:ℝ) := by
  unfold load
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i <;> norm_num [corr,rowEnergy,Fin.sum_univ_four,excess,N] <;> ring

theorem load_ge (e : Edges) : 1 ≤ load (corr e) := by
  rw [load_excess]
  have hh := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => zero_le_one)
    (fun i _ => le_add_of_nonneg_right (a := (1:ℝ)) (excess_nonneg e i))
  rw [Finset.prod_const_one] at hh
  exact Real.one_le_rpow hh (by norm_num)

theorem load_log (e : Edges) : 4*log (load (corr e)) = ∑ i, log (1+excess e i) := by
  have hp (i) := add_pos_of_pos_of_nonneg zero_lt_one (excess_nonneg e i)
  rw [load_excess,log_rpow (Finset.prod_pos (fun i _ => hp i)),
    log_prod (fun i _ => (hp i).ne')]
  ring

theorem excess_sum (e : Edges) :
    ∑ i, excess e i = 2*S e := by
  norm_num [Fin.sum_univ_four,excess,S]
  ring

theorem excess_var (e : Edges) {t : ℝ} (hs : S e = 2*t) :
    ∑ i, ((excess e i)^2 - t*excess e i) = Q e := by
  rw [show t = S e/2 by linarith only [hs]]
  norm_num [Fin.sum_univ_four,excess,Q,S]
  ring

theorem load_lower {e : Edges} {t : ℝ} (ht : 0 < t) (hs : S e = 2*t) :
    1+t - jSlope t * Q e/4 ≤ load (corr e) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => quadratic_log ht (excess_nonneg e i)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    excess_sum,hs,excess_var e hs,← load_log] at hh
  have hl := log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le (load_ge e))
    (by positivity : 0 < 1+t))
  rw [log_div (zero_lt_one.trans_le (load_ge e)).ne' (by positivity),J_identity ht.le] at hl
  field_simp at hh hl
  linarith only [hh,hl]

theorem Q_upper {e : Edges} (hp : (corr e).PosSemidef) : Q e ≤ 3 := by
  have h (i j : Fin 4) : ‖corr e i j‖ ≤ 1 := by
    have he := psd_edge hp i j
    have hu (k : Fin 4) : corr e k k = 1 := by fin_cases k <;> rfl
    simpa [hu] using he
  have he (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : (N x - N y)^2 ≤ 1 := by
    have ha : N x ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have hb : N y ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    nlinarith only [mul_nonneg (show 0 ≤ 1 - (N x-N y) by linarith [N_nonneg y])
      (show 0 ≤ 1 + (N x-N y) by linarith [N_nonneg x])]
  unfold Q
  linarith only [he e.p e.a (h 0 1) (h 2 3),he e.q e.b (h 0 2) (h 1 3),
    he e.r e.c (h 0 3) (h 1 2)]

end Quartet
end Lieb
