module

public import LiebMasterReductionLean.OrbitGeneration

/-!
# Reducing the comparison to singular Grams

Increasing one diagonal entry increases the difference between permanent
and immanant. Its slope is the comparison on a point stabilizer.
-/

@[expose] public section
noncomputable section
open Equiv Matrix MulAction Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ H V} {A : Matrix I I ℂ}

def marked (A : Matrix I I ℂ) (i : I) : Matrix I I ℂ :=
  let d := diagonal (fun j => if j = i then (0:ℂ) else 1)
  dᴴ * A * d + diagonal (fun j => if j = i then (1:ℂ) else 0)

theorem marked_psd (ha : A.PosSemidef) (i : I) : (marked A i).PosSemidef := by
  refine (ha.conjTranspose_mul_mul_same _).add (posSemidef_diagonal_iff.mpr ?_)
  intro j
  split <;> simp

theorem marked_row (A : Matrix I I ℂ) (i j : I) :
    marked A i i j = if i = j then 1 else 0 := by
  simp [marked,Matrix.diagonal_apply]

theorem marked_off (A : Matrix I I ℂ) {i j k : I} (hj : j ≠ i) (hk : k ≠ i) :
    marked A i j k = A j k := by
  simp [marked,Matrix.diagonal_apply,hj,hk]

def bump (i : I) (c : ℂ) := diagonal (fun j => if j = i then c else 0)

theorem bump_term (A : Matrix I I ℂ) (i : I) (c : ℂ) (g : Perm I) :
    term (A + bump i c) g = term A g + c * term (marked A i) g := by
  have he (j : I) (hj : j ≠ i) : (A + bump i c) j (g j) = A j (g j) := by
    simp [bump,diagonal_apply,hj]
  have hh : (∏ j ∈ Finset.univ.erase i, (A + bump i c) j (g j)) =
      ∏ j ∈ Finset.univ.erase i, A j (g j) :=
    Finset.prod_congr rfl fun j hj => he j (Finset.mem_erase.mp hj).1
  by_cases h : g i = i
  · have ht : (∏ j ∈ Finset.univ.erase i, marked A i j (g j)) =
        ∏ j ∈ Finset.univ.erase i, A j (g j) := by
      refine Finset.prod_congr rfl fun j hj => marked_off _ (Finset.mem_erase.mp hj).1 ?_
      exact fun he => (Finset.mem_erase.mp hj).1 (g.injective (he.trans h.symm))
    unfold term
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hh,
      ← Finset.mul_prod_erase _ (fun j => A j (g j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => marked A i j (g j)) (Finset.mem_univ i),ht]
    simp [bump,h,marked_row,add_mul]
  have hz : term (marked A i) g = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [marked_row,ite_eq_right (Ne.symm h)])
  rw [hz,mul_zero,add_zero]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp [bump,Ne.symm h]
  exact he j hj

theorem Minimal.marked_upper (hm : Minimal H) (hi : ρ.IsIrreducible)
    (ha : A.PosSemidef) (i : I) :
    immanant ρ.character (marked A i) ≤ (marked A i).permanent := by
  have : Nonempty I := ⟨i⟩
  let T := stabilizer H i
  have ht : T ≠ ⊤ := by
    obtain ⟨g,hg⟩ := hm.moved i
    exact fun h => hg (MulAction.mem_stabilizer_iff.mp (show g ∈ T from h.symm ▸ Subgroup.mem_top _))
  rw [immanant,inv_mul_le_iff₀ (Inertia.degree_pos ρ hi),Representation.char_one]
  rw [← Finset.sum_filter_of_ne (p := fun g => g ∈ T)
    (f := fun g : H => ρ.character g * term (marked A i) g.val) (by
      intro g _ hg
      by_contra hn
      have he : g.val i ≠ i := fun h => hn (MulAction.mem_stabilizer_iff.mpr h)
      exact hg (by rw [term,Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [marked_row,ite_eq_right he.symm]),mul_zero]))]
  rw [Finset.sum_subtype _ (p := fun g => g ∈ T) (fun g => by simp)]
  exact Inertia.subgroup_upper hm ht (Inertia.restricted ρ T) (marked_psd ha i)

theorem Minimal.bump_upper (hm : Minimal H) (hi : ρ.IsIrreducible) (ha : A.PosSemidef)
    (h : immanant ρ.character A ≤ A.permanent) (i : I) {c : ℂ} (hc : 0 ≤ c) :
    immanant ρ.character (A + bump i c) ≤ (A + bump i c).permanent := by
  have he : (A + bump i c).permanent = A.permanent + c * (marked A i).permanent := by
    rw [perm_rows,perm_rows,perm_rows,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => bump_term A i c g
  rw [he]
  refine le_trans (le_of_eq ?_) (add_le_add h (mul_le_mul_of_nonneg_left (hm.marked_upper hi ha i) hc))
  simp only [immanant,bump_term,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

theorem Minimal.diagonal_upper (hm : Minimal H) (hi : ρ.IsIrreducible) (ha : A.PosSemidef)
    (h : immanant ρ.character A ≤ A.permanent) {c : ℂ} (hc : 0 ≤ c) :
    immanant ρ.character (A + c • 1) ≤ (A + c • 1).permanent := by
  have he : (c • (1 : Matrix I I ℂ)) = ∑ i, bump i c := by
    ext j k
    simp [Matrix.sum_apply,bump,Matrix.diagonal_apply,Matrix.one_apply]
  rw [he]
  suffices ∀ S : Finset I, (A + ∑ i ∈ S, bump i c).PosSemidef ∧
      immanant ρ.character (A + ∑ i ∈ S, bump i c) ≤ (A + ∑ i ∈ S, bump i c).permanent from
    (this _).2
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using And.intro ha h
  | @insert i S hin ih =>
    rw [Finset.sum_insert hin,add_comm (bump i c),← add_assoc]
    refine ⟨ih.1.add (posSemidef_diagonal_iff.mpr ?_),hm.bump_upper hi ih.1 ih.2 _ hc⟩
    intro j
    exact ite_nonneg hc le_rfl

end Lieb.Reduction
