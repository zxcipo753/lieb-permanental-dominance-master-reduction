module

public import LiebMasterReductionLean.SymmetricWords

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Marginal
open Tilt
variable {n d : ℕ}

theorem row_expansion (M : Square (n+1)) (i : Fin (n+1)) :
    M.permanent = ∑ j, M i j * omitted M i j := by
  cases n with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simpa [omitted] using perm_row_zero M
  | succ n =>
    let σ := Perm.decomposeFin'Symm i (1 : Perm (Fin (n+1)))
    have e : M.permanent = (M.submatrix σ id).permanent := by
      rw [permanent,permanent]
      exact (Equiv.sum_comp (Equiv.mulLeft σ) (fun p => ∏ k, M (p k) k)).symm
    rw [e,perm_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rfl

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

def weighted (Y : Matrix I K ℂ) (u : K → I → ℝ) : Matrix K K ℂ :=
  Matrix.of fun i j => (Yᴴ * diagReal (u i) * Y) i j

theorem product_moment (Y : Matrix I K ℂ) (u : K → I → ℝ) :
    moment (coeff Y) (fun x => ∏ k, u k (x k)) = (weighted Y u).permanent := by
  rw [moment_form,perm_rows]
  apply Finset.sum_congr rfl
  intro σ _
  have hs (i j) : weighted Y u i j = ∑ k, star (Y k i) * ↑(u i k) * Y k j := by
    rw [weighted,of_apply,Matrix.mul_apply]
    simp only [diagReal,mul_diagonal,Matrix.conjTranspose_apply]
  simp only [hs,Fintype.prod_sum, Finset.prod_mul_distrib,coeff,star_prod,
    star_star,Complex.ofReal_prod]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e := Fintype.prod_equiv σ (fun i => Y (x i) (σ i))
    (fun i => Y ((x ∘ σ.symm) i) i) (fun i => by simp)
  rw [← e]
  ring

theorem diagonal_moment (Y : Matrix I K ℂ) (u : I → ℝ) :
    moment (coeff Y) (fun x => ∏ k, u (x k)) = (Yᴴ * diagReal u * Y).permanent :=
  product_moment Y (fun _ => u)

theorem marked_moment (Y : Matrix I (Fin (n+1)) ℂ) (u : I → ℝ) (i : Fin (n+1)) :
    moment (coeff Y) (fun x => u (x i)) =
      ∑ j, (Yᴴ * diagReal u * Y) i j * omitted (Yᴴ * Y) i j := by
  let w (k : Fin (n+1)) := if k = i then u else fun _ => (1:ℝ)
  have he (x : Fin (n+1) → I) : u (x i) = ∏ k, w k (x k) := by
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro k _ h; simp [w,h]
    simp
  rw [funext he,product_moment,row_expansion _ i]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : (weighted Y w).submatrix i.succAbove j.succAbove =
      (Yᴴ * Y).submatrix i.succAbove j.succAbove := by
    ext k l
    simp [weighted,w, Fin.succAbove_ne,diagReal]
  rw [omitted,omitted,of_apply,of_apply,hm]
  simp [weighted,w]

end Marginal
end Lieb
