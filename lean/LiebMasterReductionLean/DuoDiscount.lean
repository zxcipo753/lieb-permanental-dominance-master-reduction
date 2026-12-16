module

public import LiebMasterReductionLean.DuoPattern

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def discountLog (A : Pack 4 b) (i j : Fin b) (u : Perm (Fin 2)) : ℝ :=
  if j = i then 3 * edgeLog A (i,0) (i,1) else ∑ r, edgeLog A (i,r) (j,u r)

theorem local_discountLog (A : Pack 4 b) (σ : Perm (Fin b)) (τ : Fin b → Perm (Fin 2))
    (c : Index b → Fin 3) (i : Fin b) :
    (∑ r : Fin 2, ∑ k, if pick σ c k (i,r) then edgeLog A (i,r) (lift σ τ (i,r)) else 0) =
      discountLog A i (σ i) (τ i) := by
  by_cases e : σ i = i
  · simp [pick,discountLog,lift_apply,e]
  simp [pick,discountLog,lift_apply,e]

theorem sum_discountLog (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (σ : Perm (Fin b)) (τ : Fin b → Perm (Fin 2)) :
    ∑ i, discountLog A i (σ i) (τ i) ≤ budget A / 2 := by
  obtain ⟨c,hc⟩ := shades σ τ
  have ht (k : Fin 3) :
      (∑ i, if pick σ c k i then edgeLog A i (lift σ τ i) else 0) ≤ budget A / 6 := by
    rw [← Finset.sum_filter]
    apply edgeLog_bound hp hu
    exact fun i hi hg => disjoint_pick hc k i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hg).2
  have h := Finset.sum_le_sum (s:=Finset.univ) fun k _ => ht k
  rw [Finset.sum_comm,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  simp_rw [local_discountLog] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end Duo
end Lieb
