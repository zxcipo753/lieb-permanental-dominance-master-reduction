module

public import LiebMasterReductionLean.CommutingImage

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SignCode
variable {b : ℕ}

abbrev Bits (b : ℕ) := Fin b → ℤˣ

def bit (i : Fin b) (t : ℤˣ) : Bits b := Pi.mulSingle i t

def pair (i j : Fin b) := bit i (-1)*bit j (-1)

theorem value (i : Fin b) (t : ℤˣ) (k : Fin b) : bit i t k = if k = i then t else 1 :=
  Pi.mulSingle_apply _ _ _

theorem total (i : Fin b) (t : ℤˣ) : ∏ k, bit i t k = t := by simp [value]

theorem pair_total (i j : Fin b) : ∏ k, pair i j k = 1 := by
  simp only [pair,Pi.mul_apply,Finset.prod_mul_distrib,total,Int.units_mul_self]

theorem chain (i j k : Fin b) : pair i k * pair j k = pair i j := by
  unfold pair
  rw [mul_mul_mul_comm,show bit k (-1)*bit k (-1) = 1 from
    funext fun _ => Int.units_mul_self _,mul_one]

theorem pair_self (i : Fin b) : pair i i = 1 := funext fun _ => Int.units_mul_self _

theorem permute (p : Perm (Fin b)) (i j k : Fin b) :
    pair (p i) (p j) (p k) = pair i j k := by
  simp only [pair,Pi.mul_apply,value,p.injective.eq_iff]

theorem generate (K : Subgroup (Bits b)) (j : Fin b)
    (hp : ∀ i, pair i j ∈ K) {s : Bits b} (hs : ∏ i, s i = 1) : s ∈ K := by
  have hh (i : Fin b) : bit i (s i)*bit j (s i) ∈ K := by
    rcases Int.units_eq_one_or (s i) with h|h
    · rw [h]
      simp [show ∀ i : Fin b, bit i 1 = 1 by intro k; funext l; simp [value]]
    rw [h]
    exact hp i
  have he := K.prod_mem (t:=Finset.univ) (fun i _ => hh i)
  have ha : (∏ i, bit i (s i)) = s := by
    funext k
    simp only [Finset.prod_apply,value,Fintype.prod_ite_eq]
  have hb : (∏ i, bit j (s i)) = 1 := by
    funext k
    by_cases h : k = j <;> simp [Finset.prod_apply,value,h,hs]
  rwa [Finset.prod_mul_distrib,ha,hb,mul_one] at he

end SignCode
end Lieb
