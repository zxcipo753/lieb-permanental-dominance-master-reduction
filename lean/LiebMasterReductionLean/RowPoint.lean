module

public import LiebMasterReductionLean.Scales

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Rows

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Table (n : ℕ) := Fin n → Vec n

def energy (x : Vec n) := ∑ i, x i ^ 2
def mass (x : Vec n) := ∑ i, x i
def good (x : Vec n) := 0 ≤ x ∧ energy x = 1
def admissible (A : Table n) := ∀ i, good (A i)
def per (A : Table n) := (Matrix.of A).permanent
def weight (A : Table n) := ∑ i, mass (A i)

theorem compact_rows (n : ℕ) : IsCompact {x : Vec n | good x} := by
  have hc : IsCompact (Set.Icc (0 : Vec n) 1) := isCompact_Icc
  have he : Continuous (energy (n := n)) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow _
  have hs : {x : Vec n | good x} = Set.Icc 0 1 ∩ {x | energy x = 1} := by
    ext x
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨⟨hx,?_⟩,he⟩
      intro i
      have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => x j^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      change x i ≤ 1
      unfold energy at he
      nlinarith
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [hs]
  exact hc.inter_right (isClosed_eq he continuous_const)

theorem compact_tables (n : ℕ) : IsCompact {A : Table n | admissible A} :=
  isCompact_pi_infinite (fun _ => compact_rows n)

theorem admissible_id (n : ℕ) : ∃ A : Table n, admissible A := by
  refine ⟨fun i j => if i = j then 1 else 0,fun i => ⟨?_,?_⟩⟩
  · intro j
    simp only [Pi.zero_apply]
    split <;> norm_num
  simp [energy,ite_pow]

theorem per_continuous (n : ℕ) : Continuous (per (n := n)) := by
  unfold per Matrix.permanent
  exact continuous_finsetSum _ fun g _ => continuous_finsetProd _ fun i _ =>
    (continuous_apply i).comp (continuous_apply (g i))

theorem weight_continuous (n : ℕ) : Continuous (weight (n := n)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_apply j).comp (continuous_apply i)

structure Best (A : Table n) : Prop where
  goodRows : admissible A
  maximum : ∀ B : Table n, admissible B → per B ≤ per A
  tie : ∀ B : Table n, admissible B → per B = per A → weight B ≤ weight A

theorem best_exists (n : ℕ) : ∃ A : Table n, Best A := by
  have hc := compact_tables n
  obtain ⟨A,ha,hmax⟩ := hc.exists_isMaxOn (admissible_id n) (per_continuous n).continuousOn
  have hs := hc.inter_right (isClosed_eq (per_continuous n) (continuous_const (y := per A)))
  obtain ⟨B,⟨hb,hb'⟩,ht⟩ := hs.exists_isMaxOn ⟨A,ha,rfl⟩ (weight_continuous n).continuousOn
  change per B = per A at hb'
  exact ⟨B,hb,fun C hC => (hmax hC).trans_eq hb'.symm,
    fun C hC he => ht (show C ∈ {a | admissible a} ∩ {x | per x = per A} from ⟨hC,he.trans hb'⟩)⟩

def put (A : Table n) (i j : Fin n) (v w : Vec n) : Table n :=
  Function.update (Function.update A i v) j w

variable {A : Table n} {i j : Fin n}

theorem put_same (A : Table n) (i j : Fin n) : put A i j (A i) (A j) = A := by
  simp [put,Function.update_eq_self]

theorem put_good (hA : admissible A) {v w : Vec n} (hv : good v) (hw : good w) :
    admissible (put A i j v w) := by
  intro k
  unfold put
  by_cases h : k = j
  · subst k
    rwa [Function.update_self]
  rw [Function.update_of_ne h]
  by_cases h' : k = i
  · subst k
    rwa [Function.update_self]
  rw [Function.update_of_ne h']
  exact hA _

theorem put_weight (A : Table n) (hij : i ≠ j) (v w : Vec n) :
    weight (put A i j v w) = weight A - mass (A i) - mass (A j) + mass v + mass w := by
  have he (B : Table n) (k : Fin n) (z : Vec n) :
      weight (Function.update B k z) = weight B - mass (B k) + mass z := by
    rw [weight, weight, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun i => mass (B i)) (Finset.mem_univ k), Function.update_self]
    rw [Finset.sum_congr rfl (g := fun i => mass (B i)) (fun i hi => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1])]
    ring
  rw [put, he, he, Function.update_of_ne hij.symm]
  ring

end Rows
end Lieb
