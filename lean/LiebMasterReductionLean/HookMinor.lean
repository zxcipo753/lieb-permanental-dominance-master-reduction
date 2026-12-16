module

public import LiebMasterReductionLean.StandardGiant
public import LiebMasterReductionLean.BarrierBlock

/-!
# Exterior powers of the permutation representation

On each invariant subset the character contributes the sign of the
restricted permutation. Its sum against the Gram monomials is a product
of the determinant on that subset and the permanent on its complement.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Hook

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def minor (A : Matrix I I ℂ) (s : Finset I) : Matrix ↥s ↥s ℂ :=
  A.submatrix Subtype.val Subtype.val

def value (A : Matrix I I ℂ) (s : Finset I) :=
  (minor A s).det * (minor A sᶜ).permanent

def part (s : Finset I) (g : Perm I) : ℂ :=
  ∑ p : Perm ↥s × Perm ↥(sᶜ : Finset I),
    if Barrier.join s p = g then signCast (Perm.sign p.1) else 0

def exterior (k : ℕ) (g : Perm I) := ∑ s ∈ Finset.univ.powersetCard k, part s g

def character : ℕ → Perm I → ℂ
  | 0 => exterior 0
  | k+1 => fun g => exterior (k+1) g - character k g

theorem part_one (s : Finset I) : part s 1 = 1 := by
  have he : Barrier.join s 1 = 1 := by simp [Barrier.join]
  simp only [part,← he,(Barrier.join_injective s).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Prod.fst_one,map_one]

theorem exterior_one (k : ℕ) :
    exterior k (1 : Perm I) = (Fintype.card I).choose k := by
  simp [exterior,part_one,Finset.card_powersetCard]

theorem part_sum (A : Matrix I I ℂ) (s : Finset I) :
    ∑ g : Perm I, part s g * term A g = value A s := by
  simp only [part,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hd : (minor A s).det = ∑ g, signCast (Perm.sign g) * term (minor A s) g := by
    rw [← det_transpose (minor A s),det_apply']
    rfl
  rw [value,hd,perm_rows,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc]
  apply congrArg (signCast (Perm.sign g) * ·)
  rw [term,← Finset.prod_mul_prod_compl s]
  congr 1
  · rw [Finset.prod_subtype _ (p := fun i => i ∈ s) (fun i => Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ => congrArg (A i.val) (Barrier.join_left _ i.property)
  · rw [Finset.prod_subtype _ (p := fun i => i ∈ sᶜ) (fun i => Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ => congrArg (A i.val) (Barrier.join_right _ i.property)

theorem exterior_sum (A : Matrix I I ℂ) (k : ℕ) :
    ∑ g, exterior k g * term A g = ∑ s ∈ Finset.univ.powersetCard k, value A s := by
  simp only [exterior,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [part_sum]

omit [Fintype I] in
theorem insert_cut (hp : A.PosSemidef) {s : Finset I} {i : I} (hi : i ∉ s) :
    (minor A (insert i s)).det ≤ A i i * (minor A s).det ∧
    A i i * (minor A s).permanent ≤ (minor A (insert i s)).permanent := by
  let e := (Fintype.equivFin ↥s).symm
  let f : Fin (Fintype.card ↥s + 1) → ↥(insert i s) :=
    Fin.cons ⟨i,Finset.mem_insert_self ..⟩ (fun k => ⟨(e k).val,Finset.mem_insert_of_mem (e k).property⟩)
  have hf : Function.Injective f := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨k,hk⟩
      exact hi ((show (e k).val = i from congrArg Subtype.val hk) ▸ (e k).property)
    · intro x y h
      exact e.injective (Subtype.ext (congrArg (fun j : ↥(insert i s) => j.val) h))
  let u := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simp [hi]⟩)
  let M := minor A (insert i s)
  have hh : (M.submatrix u u).PosSemidef := (hp.submatrix _).submatrix _
  have he : tailMatrix (M.submatrix u u) = (minor A s).submatrix e e := by
    ext j k
    simp [tailMatrix,u,f,minor,M]
  have hd := det_single_cut hh
  have hq := perm_single_cut hh
  rw [det_submatrix_equiv_self,he,det_submatrix_equiv_self] at hd
  rw [perm_reindex,he,perm_reindex] at hq
  exact ⟨hd,hq⟩

theorem value_step (hp : A.PosSemidef) {s : Finset I} {i : I} (hi : i ∉ s) :
    value A (insert i s) ≤ value A s := by
  have he : sᶜ = insert i ((insert i s : Finset I)ᶜ) := by
    ext j
    by_cases h : j = i <;> simp [h,hi]
  have h₁ := (insert_cut hp hi).1
  have h₂ := (insert_cut hp (s := (insert i s : Finset I)ᶜ) (i := i) (by simp)).2
  rw [← he] at h₂
  unfold value
  refine (mul_le_mul_of_nonneg_right h₁ (permanent_nonneg (hp.submatrix _))).trans ?_
  rw [mul_comm (A i i),mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (hp.submatrix _).det_nonneg

theorem value_empty (A : Matrix I I ℂ) : value A ∅ = A.permanent := by
  rw [value,det_isEmpty,one_mul,Finset.compl_empty]
  exact perm_reindex A (show ↥(Finset.univ : Finset I) ≃ I from
    ⟨Subtype.val,fun i => ⟨i,Finset.mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩)

theorem value_le (hp : A.PosSemidef) (s : Finset I) : value A s ≤ A.permanent := by
  induction s using Finset.induction_on with
  | empty => exact (value_empty A).le
  | insert i s hi ih => exact (value_step hp hi).trans ih

end Lieb.Reduction.Hook
