module

public import LiebMasterReductionLean.BarrierSingleton
public import LiebMasterReductionLean.LevelTopToll
public import LiebMasterReductionLean.LevelAllowance

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
/-- The inverse spacing parameter for weighted deletions. -/
def ρ : ℝ := (1.003 : ℝ)⁻¹
def scale (n : ℕ) := ρ ^ n
def weight (n : ℕ) := scale n ^ 4
def survive (n : ℕ) := scale n ^ 5
def mass (n : ℕ) := (1-ρ^5)*survive n

theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem rho_lt : ρ < 1 := by norm_num [ρ]
theorem rho_floor : 0.988 ≤ ρ^4 := by norm_num [ρ]
theorem rho_cap : ρ^4 < 1 := by norm_num [ρ]
theorem scale_pos (n : ℕ) : 0 < scale n := pow_pos rho_pos n
theorem scale_zero : scale 0 = 1 := pow_zero _
theorem scale_add (m n : ℕ) : scale (m+n) = scale m * scale n := pow_add _ _ _
theorem scale_le {m n : ℕ} (h : m ≤ n) : scale n ≤ scale m :=
  pow_le_pow_of_le_one rho_pos.le rho_lt.le h
theorem weight_pos (n : ℕ) : 0 < weight n := pow_pos (scale_pos n) 4
theorem weight_alt (n : ℕ) : weight n = (ρ^4)^n := by
  rw [weight,scale,← pow_mul,← pow_mul,mul_comm]
theorem weight_one {n : ℕ} : weight n = 1 ↔ n = 0 := by
  rw [weight_alt]
  exact ⟨fun h => by
    by_contra h'
    exact (pow_lt_one₀ (by norm_num [ρ] : 0 ≤ ρ^4) rho_cap h').ne h,fun h => by rw [h,pow_zero]⟩
theorem survive_pos (n : ℕ) : 0 < survive n := pow_pos (scale_pos n) 5
theorem survive_zero : survive 0 = 1 := by rw [survive,scale_zero,one_pow]
theorem survive_add (m n : ℕ) : survive (m+n) = survive m*survive n := by
  rw [survive,scale_add,mul_pow]; rfl
theorem mass_add (m n : ℕ) : mass (m+n) = survive m*mass n := by
  rw [mass,survive_add,mass,mul_left_comm]
theorem mass_pos (n : ℕ) : 0 < mass n :=
  mul_pos (by norm_num [ρ]) (survive_pos _)

def Linked {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℝ) :=
  ∀ H : Finset ι, H.Nonempty → Hᶜ.Nonempty → ∃ i ∈ H, ∃ j ∉ H, N i j ≠ 0

structure Net (ι : Type) [Fintype ι] where
  N : Matrix ι ι ℝ
  sym : N.IsSymm
  nn : ∀ i j, 0 ≤ N i j
  diag : ∀ i, N i i = 0
  cap : ∀ i j, N i j ≤ 1
  level : ι → ℕ
  top : ∃ i, level i = 0
  lo : ∀ i, 0.7 * ρ^4 * weight (level i) ≤ (N *ᵥ (weight ∘ level)) i
  hi : ∀ i, level i ≠ 0 → (N *ᵥ (weight ∘ level)) i ≤ 0.7 * weight (level i)

end Levels
end Lieb
