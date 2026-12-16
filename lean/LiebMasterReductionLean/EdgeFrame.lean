module

public import LiebMasterReductionLean.SquareBudget

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace TwoEnds
open Real Route Discount SparseRow
variable {a b k : ℕ} {A : Pack a b} {M : Matrix (Fin b) (Fin b) ℝ}

open Balance Panels
structure Framed (A : Pack a b) (M : Matrix (Fin b) (Fin b) ℝ) (k : ℕ)
    : Prop extends Budget A M k where
  roots : ∀ r, A r r = 1
  degree : a*k = 2
  symm : M.IsSymm
  cap : ∀ i j, M i j ≤ 1
  rows : ∀ i j, i ≠ j → M i j ^ a ≤ ∏ r, rowEnergy (block A i j) r

theorem Framed.delete {Y : Pack a (b+1)} {T : Matrix (Fin (b+1)) (Fin (b+1)) ℝ}
    (h : Framed Y T k) (z : Fin (b+1)) :
    Framed (deletePacket Y z) (face T z) k := by
  refine ⟨h.toBudget.delete z,fun r => h.roots (z.succAbove r.1,r.2),h.degree,
    h.symm.submatrix _,fun _ _ => h.cap _ _,?_⟩
  exact fun _ _ hij => h.rows _ _ (Fin.succAbove_right_injective.ne hij)

theorem Framed.frame_bound (h : Framed A M k) (i j : Fin b) :
    frame 0 M i j ^ a ≤ ∏ r, rowEnergy (block A i j) r := by
  by_cases e : i = j
  · subst j
    simp only [frame,Pi.zero_apply,ite_true,add_zero,h.diag,one_pow]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _ => zero_le_one)
      (fun r _ => Five.unit_energy h.roots i r)
  rw [frame,ite_eq_right e,zero_add]
  exact h.rows i j e

def gain (x : ℝ) := 2*(Panels.phi x - Panels.cost x)

theorem Framed.lower (h : Framed A M k) {x : Fin b → ℝ}
    (hx : ∀ i, 0 ≤ x i) (he : Balance.update 0 M x = x) :
    (∑ i, gain (x i)) ≤ log (A.permanent.re^k) := by
  have : NeZero a := ⟨fun e => by have h₁ := h.degree; rw [e,zero_mul] at h₁; contradiction⟩
  have hc := covariance_of_tilt gaussian_tilt _ A h.psd h.roots (fun r => coefficient (x r.1))
    (fun r => coefficient_nonneg (hx r.1))
  rw [Fintype.sum_prod_type] at hc
  simp only [variance_increment] at hc
  rw [log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hv := packet_average (hx i) (variance_lower h.roots hx i)
    (frame_product hx (fun _ => le_rfl) h.nn he h.frame_bound i)
  have hd : (2:ℝ) = k*(a:ℝ) := by exact_mod_cast (h.degree.symm.trans (Nat.mul_comm _ _))
  rw [gain,hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)

end TwoEnds
end Lieb
