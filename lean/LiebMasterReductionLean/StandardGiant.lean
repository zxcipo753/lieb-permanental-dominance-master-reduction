module

public import LiebMasterReductionLean.CofactorSum
public import LiebMasterReductionLean.Gibbs

/-!
# The standard character and its sign twist on the natural action

The ordinary sum uses single-slot permanent cuts. Its sign twist uses the
sum of principal cofactors. Their average handles the alternating action.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ}

def standard (g : Perm (Fin n)) : ℂ := (∑ i, if g i = i then (1:ℂ) else 0) - 1

namespace Minors
open Reveal

theorem fixed_weight (A : Square (n+1)) (i : Fin (n+1))
    (w : Perm (Fin (n+1)) → ℂ) :
    (∑ g, (if g i = i then (1:ℂ) else 0) * (w g * term A g)) =
      A i i * ∑ g, w (extendAway i g) * term (A.submatrix i.succAbove i.succAbove) g := by
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun g _ => extendAway i g) ?_ ?_ ?_ ?_
  · exact fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, extend_home i g⟩
  · exact fun _ _ _ _ he => extend_inj i he
  · intro g hg
    obtain ⟨t,ht⟩ := extend_surj i g (Finset.mem_filter.mp hg).2
    exact ⟨t,Finset.mem_univ _,ht⟩
  · intro g _
    rw [term,term,Fin.prod_univ_succAbove (fun k => A k (extendAway i g k)) i, extend_home]
    simp only [extend_off, submatrix_apply,mul_left_comm]

theorem weighted (A : Square (n+1)) (w : Perm (Fin (n+1)) → ℂ) :
    (∑ g, standard g * (w g * term A g)) =
      (∑ i, A i i * ∑ g, w (extendAway i g) * term (A.submatrix i.succAbove i.succAbove) g) -
      ∑ g, w g * term A g := by
  simp only [standard,sub_mul,one_mul,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [fixed_weight]

theorem standard_le {A : Square (n+1)} (hp : A.PosSemidef) :
    (∑ g, standard g * term A g) ≤ (n:ℂ) * A.permanent := by
  have he := weighted A (fun _ => 1)
  simp only [one_mul,term,← perm_rows] at he
  have h (i : Fin (n+1)) : A i i * (A.submatrix i.succAbove i.succAbove).permanent ≤
      A.permanent := by
    let e := (finSuccEquiv (n := n)).trans (finSuccEquiv' i).symm
    have ht := perm_single_cut (hp.submatrix e)
    rw [perm_reindex] at ht
    exact ht
  unfold term
  rw [he,sub_le_iff_le_add]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul]

theorem signed_sum (A : Square n) :
    (∑ g, signCast (Perm.sign g) * term A g) = A.det := by
  rw [← det_transpose A,det_apply']
  rfl

theorem signed_unit {A : Square (n+2)} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    (∑ g, standard g * (signCast (Perm.sign g) * term A g)) ≤ (↑(n+1 : ℕ) : ℂ) * A.permanent := by
  rw [weighted A (fun g => signCast (Perm.sign g))]
  simp only [extendAway,Perm.sign_extendDomain,hu,one_mul,signed_sum]
  exact sum_D hp hu

theorem signed_le {A : Square (n+2)} (hp : A.PosSemidef) :
    (∑ g, standard g * (signCast (Perm.sign g) * term A g)) ≤ (↑(n+1 : ℕ) : ℂ) * A.permanent := by
  obtain ⟨B,w,hb,hu,_,he⟩ := normalize_all hp
  let c : ℂ := ↑((∏ i, w i)^2 : ℝ)
  have hc : 0 ≤ c := Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩
  have ht (g : Perm (Fin (n+2))) : term A g = c * term B g := by
    rw [term,scaled_term (fun i => (w i:ℂ)) (fun i => (w i:ℂ)) he]
    simp only [c,Complex.ofReal_pow,Complex.ofReal_prod,sq,term]
  simp_rw [ht]
  rw [normalized_permanent he]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (signed_unit hb hu) hc).trans_eq (mul_left_comm _ _ _))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

theorem even_le {A : Square (n+2)} (hp : A.PosSemidef) :
    (∑ g : alternatingGroup (Fin (n+2)), standard g.val * term A g.val) ≤
      (↑(n+1 : ℕ) : ℂ) * A.permanent := by
  refine (mul_le_mul_iff_right₀ (by norm_num : (0:ℂ) < 2)).mp ?_
  rw [two_mul ((↑(n+1 : ℕ) : ℂ) * A.permanent)]
  refine le_trans (le_of_eq ?_) (add_le_add (standard_le hp) (signed_le hp))
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ alternatingGroup (Fin (n+2))))
    (by intro g; simp : ∀ g, g ∈ Finset.univ.filter (· ∈ alternatingGroup (Fin (n+2))) ↔
      g ∈ alternatingGroup (Fin (n+2))) (fun g => standard g * term A g),
    Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rcases Int.units_eq_one_or (Perm.sign g) with h|h
  · rw [ite_eq_left (show g ∈ alternatingGroup (Fin (n+2)) from h),h,map_one,one_mul,two_mul]
  · have hn : g ∉ alternatingGroup (Fin (n+2)) := by change Perm.sign g ≠ 1; rw [h]; decide
    rw [ite_eq_right hn,h]
    simp [signCast]

end Minors

def IsStandard (H : Subgroup (Perm (Fin n))) (χ : H → ℂ) : Prop :=
  (∀ g, χ g = standard g.val) ∨
    (∀ g, χ g = standard g.val * signCast (Perm.sign g.val))

theorem standard_giant {H : Subgroup (Perm (Fin n))} (hn : 2 ≤ n)
    (ha : alternatingGroup (Fin n) ≤ H) {χ : H → ℂ} (hs : IsStandard H χ)
    {A : Square n} (hp : A.PosSemidef) : immanant χ A ≤ A.permanent := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : Nontrivial (Fin (m+2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h₁ : standard (1 : Perm (Fin (m+2))) = (↑(m+1 : ℕ) : ℂ) := by
    simp [standard]; ring
  have hh : χ 1 = (↑(m+1 : ℕ) : ℂ) := by
    rcases hs with h|h <;> simp [h,h₁]
  rw [immanant,hh,inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
  rcases giant_dichotomy ha with rfl|rfl
  · have he (g : alternatingGroup (Fin (m+2))) : χ g = standard g.val := by
      rcases hs with h|h
      · exact h g
      rw [h,show Perm.sign g.val = 1 from g.property,map_one,mul_one]
    simp_rw [he]
    convert Minors.even_le hp using 1
    congr 5
    exact Subsingleton.elim _ _
  · have ht : (∑ g, χ g * term A g.val) = ∑ g, χ (Subgroup.topEquiv.symm g) * term A g :=
      Equiv.sum_comp Subgroup.topEquiv.toEquiv (fun g => χ (Subgroup.topEquiv.symm g) * term A g)
    rw [ht]
    rcases hs with h|h
    · simp_rw [h]
      exact Minors.standard_le hp
    · simp_rw [h,mul_assoc]
      exact Minors.signed_le hp

end Lieb.Reduction
