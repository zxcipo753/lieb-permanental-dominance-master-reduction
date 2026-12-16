module

public import LiebMasterReductionLean.LevelEnvelope

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real Panels
variable {x k t : ℝ} {u : Fin 4 → ℝ} {s : Schedule}

theorem grouped (h : s.Fits) (hx : validShape x) {n : ℕ} (ht : 0 ≤ t)
    (hu : ∀ i, 0 < u i) (he : (x+s.k n*threshold x+t)^4 ≤ ∏ i, x*(1+u i)) :
    s.F x n t ≤ (∑ i, (phi (u i) - s.k n*x*J (u i))) + 4*log x := by
  obtain ⟨hy,hl⟩ := middle_lower hx (s.pos n) ht hu he
  refine (h x hx n t (middle u) ht hy hl).trans ?_
  have hv := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => single_gain hx.pos (s.pos n).le hy (hu i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_add_distrib] at hv
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← middle_log,sub_self,mul_zero,add_zero] at hv
  linarith only [hv]

open Nested Route
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ} {c : Fin b → ℝ}

theorem increment_pos (h : Shape A L) (hu : ∀ r, A r r = 1) (hc : ∀ i, 0 ≤ c i)
    {i : Fin b} (hi : 0 < c i) (r : Fin 4) :
    0 < var A (fun j => Nested.scale L j*c j) i r := by
  rw [var_eq]
  exact (mul_pos (zero_lt_one.trans_le (Five.unit_energy hu i r))
    (mul_pos (Nested.scale_pos h i) hi)).trans_le
      (Finset.single_le_sum (f:=fun j => rowEnergy (block A i j) r * (Nested.scale L j*c j))
        (fun j _ => mul_nonneg (energy_nonneg _ _) (mul_nonneg (Nested.scale_pos h j).le (hc j)))
        (Finset.mem_univ i))

theorem sum_load (h : Shape A L) (hn : ∀ i j, 0 ≤ L i j) (c : Fin b → ℝ) (i : Fin b) :
    ∑ j, load L i j * c j =
      c i*threshold (Nested.scale L i)+∑ j, √(edges L i j)*c j := by
  rw [mul_comm (c i)]
  simp [load_eq h hn,add_mul,ite_mul,Finset.sum_add_distrib]

end Levels
end Lieb
