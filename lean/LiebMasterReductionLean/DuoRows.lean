module

public import LiebMasterReductionLean.DuoFixed
public import LiebMasterReductionLean.Reveal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def radius (A : Pack 4 b) (k : Index b → ℝ) (x : Index b) :=
  ∑ y ∈ Finset.univ.erase x, adjusted A k x y ^ 2

def outside (A : Pack 4 b) (k : Index b → ℝ) (i : Fin b) (r : Fin 2) :=
  ∑ j ∈ Finset.univ.erase i, ∑ s, adjusted A k (i,r) (j,s) ^ 2

theorem outside_nn (A : Pack 4 b) (k : Index b → ℝ) (i : Fin b) (r : Fin 2) :
    0 ≤ outside A k i r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_eq (A : Pack 4 b) (k : Index b → ℝ) (i : Fin b) (r : Fin 2) :
    radius A k (i,r) = outside A k i r + adjusted A k (i,r) (i,swap 0 1 r)^2 := by
  unfold radius outside
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),Fintype.sum_prod_type,
    Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [Fin.sum_univ_two]
  fin_cases r <;> norm_num <;> ring

theorem outside_sq (A : Pack 4 b) (k : Index b → ℝ) (i : Fin b) :
    Reveal.moving (discounted A k) i ^ 2 ≤ outside A k i 0 * outside A k i 1 := by
  let f (x : Index b) := adjusted A k (i,0) x
  let g (x : Index b) := adjusted A k (i,1) (x.1,swap 0 1 x.2)
  let S := (Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin 2))
  have hs : Reveal.moving (discounted A k) i = ∑ x ∈ S, f x * g x := by
    rw [Reveal.moving,Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [moving_entry A k (Finset.mem_erase.mp hj).1,Fin.sum_univ_two]
    rfl
  have he : ∑ x ∈ S, f x ^ 2 = outside A k i 0 := Finset.sum_product _ _ _
  have hg : ∑ x ∈ S, g x ^ 2 = outside A k i 1 := by
    rw [Finset.sum_product,outside]
    exact Finset.sum_congr rfl fun j _ =>
      Equiv.sum_comp (swap (0:Fin 2) 1) (fun s => adjusted A k (i,1) (j,s)^2)
  rw [hs,← he,← hg]
  exact Finset.sum_mul_sq_le_sq_mul_sq S f g

end Duo
end Lieb
