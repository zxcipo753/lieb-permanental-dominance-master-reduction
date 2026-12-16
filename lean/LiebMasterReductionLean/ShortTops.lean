module

public import LiebMasterReductionLean.MotionSum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Motion
open Transfer
variable {b a d : ℕ}

variable {X : Lists d a b}

local notation "P" => packetP (Xᴴ * X)

theorem two_disjoint (ha : 5 ≤ a) (hp : ∀ i, 0 < P i)
    (i j k l : Fin b) (hij : i ≠ j) (hkl : k ≠ l)
    (hd : Disjoint ({i,j} : Finset (Fin b)) {k,l})
    (hu : ({i,j} : Finset (Fin b)) ∪ {k,l} = Finset.univ) :
    (∏ r, P r) * ((1+5*W X i j^2)*(1+5*W X k l^2)) ≤ (Xᴴ*X).permanent.re := by
  have hA := posSemidef_conjTranspose_mul_self X
  have h := mul_le_mul (pair_five ha hp i j hij) (pair_five ha hp k l hkl)
    (mul_nonneg (Finset.prod_nonneg fun r _ => (hp r).le) (by positivity)) (value_nonneg hA _)
  have ht := h.trans (value_union hA hd)
  rwa [mul_mul_mul_comm,← Finset.prod_union hd,hu,value_univ] at ht

theorem four (ha : 5 ≤ a) (Y : Lists d a 4) :
    (Matrix.of (reciprocal Y)).permanent ≤ (Yᴴ * Y).permanent.re := by
  by_cases hp : ∀ i, 0 < packetP (Yᴴ * Y) i
  · have hh := Four.matching_bound _ (symmetric Y) (unit hp)
      (fun i j => pow_le_one₀ (nonneg Y i j) (upper hp i j))
    have ht := mul_le_mul_of_nonneg_left hh (Finset.prod_nonneg
      (s := Finset.univ) (fun i _ => (hp i).le))
    have h₁ := two_disjoint ha hp 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    have h₂ := two_disjoint ha hp 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    have h₃ := two_disjoint ha hp 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
    rw [scaled_perm hp]
    linarith only [ht,h₁,h₂,h₃]
  exact vanishing hp

theorem of_factorial (ha : 1 ≤ a) (hb : b.factorial ≤ 1+a)
    (T : Subgroup (Perm (Fin b))) (X : Lists d a b) :
    amount X T ≤ (Xᴴ * X).permanent.re := by
  apply small_group ha
  refine (Fintype.card_le_of_injective _ T.subtype_injective).trans ?_
  rwa [Fintype.card_perm,Fintype.card_fin]

theorem short (ha : 1 ≤ a) (hb : b ≤ 2 ∨ (b ≤ 4 ∧ 5 ≤ a))
    (T : Subgroup (Perm (Fin b))) (Y : Lists d a b) :
    amount Y T ≤ (Yᴴ * Y).permanent.re := by
  rcases hb with hh|⟨hh,ht⟩
  · exact of_factorial ha (by interval_cases b <;> norm_num [Nat.factorial]; omega) T Y
  rcases hh.eq_or_lt with h|h
  · subst b
    exact (amount_le Y T).trans (four ht Y)
  exact of_factorial ha (by interval_cases b <;> norm_num [Nat.factorial] <;> omega) T Y

end Motion
end Lieb
