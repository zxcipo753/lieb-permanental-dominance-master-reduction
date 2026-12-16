module

public import LiebMasterReductionLean.MotionGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Motion
open Transfer
variable {b a d : ℕ}


variable {T : Subgroup (Perm (Fin b))}

def rest (T : Subgroup (Perm (Fin b))) := (Finset.univ : Finset T).erase 1

theorem rest_ne {g : T} (hg : g ∈ rest T) : g.val ≠ 1 :=
  fun e => (Finset.mem_erase.mp hg).1 (Subtype.ext e)

theorem amount_eq (X : Lists d a b) (T : Subgroup (Perm (Fin b))) :
    amount X T = (∏ i, packetP (Xᴴ*X) i) + ∑ g ∈ rest T, contribution X g.val := by
  have he : amount X T = ∑ g : T, contribution X g.val := by
    unfold amount
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (p:=fun g => g ∈ T)
      (fun g => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) _
  rw [he,← Finset.add_sum_erase _ _ (Finset.mem_univ (1:T))]
  have hx : contribution X (1 : T).val = ∏ i, packetP (Xᴴ*X) i := by
    exact Finset.prod_congr rfl fun i _ => reciprocal_diag X i
  rw [hx]
  rfl

theorem budget_pos (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) : 0 < budget a k := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  exact sub_pos.mpr (one_lt_pow₀ (by linarith) (by omega))

theorem by_motion (ha : 1 ≤ a) (X : Lists d a b)
    (k : T → ℕ)
    (hk : ∀ g ∈ rest T, 1 ≤ k g ∧ 3*k g ≤ g.val.supportFinset.card+1)
    (hs : ∑ g ∈ rest T, (budget a (k g))⁻¹ ≤ 1) :
    amount X T ≤ (Xᴴ * X).permanent.re := by
  by_cases hp : ∀ i, 0 < packetP (Xᴴ * X) i
  · let z := (Xᴴ * X).permanent.re - ∏ i, packetP (Xᴴ * X) i
    have hz : 0 ≤ z := by
      have hh := value_product (posSemidef_conjTranspose_mul_self X) Finset.univ
      rw [value_univ] at hh
      exact sub_nonneg.mpr hh
    have hh (g) (hg : g ∈ rest T) : contribution X g.val ≤ (budget a (k g))⁻¹ * z := by
      have hm := moving ha hp g.val (hk g hg).2
      rw [← div_eq_inv_mul,le_div_iff₀ (budget_pos ha (hk g hg).1)]
      unfold z
      linarith only [hm]
    have ht := Finset.sum_le_sum hh
    rw [← Finset.sum_mul] at ht
    rw [amount_eq,add_comm,← le_sub_iff_add_le]
    exact ht.trans (mul_le_of_le_one_left hz hs)
  exact (amount_le X T).trans (vanishing hp)

theorem of_minimum (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k)
    (hm : ∀ g : T, g.val ≠ 1 → 3*k ≤ g.val.supportFinset.card+1)
    (hc : Fintype.card T ≤ (1+a)^k) (X : Lists d a b) :
    amount X T ≤ (Xᴴ * X).permanent.re := by
  refine by_motion ha X (fun _ => k) (fun g hg => ⟨hk,hm g (rest_ne hg)⟩) ?_
  rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (budget_pos ha hk)]
  rw [rest,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,budget,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  exact sub_le_sub (by exact_mod_cast hc) le_rfl

theorem small_group (ha : 1 ≤ a) (hc : Fintype.card T ≤ 1+a) (X : Lists d a b) :
    amount X T ≤ (Xᴴ * X).permanent.re := by
  apply of_minimum (k:=1) ha le_rfl _ (by simpa using hc)
  intro g hg
  have ht := Perm.two_le_card_supportFinset_of_ne_one hg
  omega

end Motion
end Lieb
