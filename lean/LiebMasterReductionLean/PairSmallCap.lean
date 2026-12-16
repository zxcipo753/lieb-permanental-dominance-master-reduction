module

public import LiebMasterReductionLean.PairEdgeCap

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

variable {s : Index b → ℝ} {x y : Index b}

theorem small_phi {z : ℝ} (hz : z ≤ 1) : PairScale.phi z ≤ z^2 := by
  rw [PairScale.phi,min_eq_left hz,← sq]
  exact div_le_self (sq_nonneg _)
    (one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num))

theorem radius_cap (h : Balanced A s) (e : x ≠ y) (hs : s x ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) (hd : D A x y ≤ c^6) : w A x y ≤ c * s x := by
  have ht : psi A x y ≤ s x ^ 2 := (h.radius x y).trans (small_phi hs)
  rw [psi,ite_eq_right e,div_le_iff₀ (Real.rpow_pos_of_pos (D_pos A x y) _)] at ht
  have he : D A x y ^ (1/3:ℝ) ≤ c^2 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (D_pos A x y).le _) (sq_nonneg c)
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [PairScale.root_cube (D_pos _ _ _).le,← pow_mul]
    exact hd
  apply le_of_sq_le_sq _ (mul_nonneg hc (h.nonneg _))
  rw [mul_pow,mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem small_cap (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Balanced A s) (e : x ≠ y)
    (hs : s x ≤ 0.1) : w A x y ≤ 1.02*s x ∧ w A x y ≤ 0.102 := by
  have ht : s x ≤ 1 := by linarith
  have he : w A x y ≤ 1.31*s x :=
    radius_cap h e ht (by norm_num) ((first_cap hp hu _ _).trans (by norm_num))
  have hw : w A x y ≤ 0.131 := by linarith
  have hd : D A x y ≤ 1.02^6 := by
    linarith only [D_upper hp hu x y,pow_le_pow_left₀ (w_nn A x y) hw 2]
  have hx := radius_cap h e ht (by norm_num) hd
  exact ⟨hx,by linarith⟩

end Duo
end Lieb
