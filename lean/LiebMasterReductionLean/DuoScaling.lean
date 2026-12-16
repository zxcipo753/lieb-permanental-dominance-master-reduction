module

public import LiebMasterReductionLean.DuoTables

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

theorem rescale {M N : Table b} {l r : Index b → ℝ}
    (he : ∀ x y, M x y = l x * N x y * r y) :
    (pack M).permanent = (∏ x, l x * r x) * (pack N).permanent := by
  rw [scaled_perm (fun i => ∏ j, l (i,j)) (fun i => ∏ j, r (i,j)) (B:=pack N),
      Finset.prod_mul_distrib,Fintype.prod_prod_type l,Fintype.prod_prod_type r]
  intro i j
  rw [pack,pack,of_apply,of_apply,
    scaled_perm (l ∘ Prod.mk i) (r ∘ Prod.mk j)
      (A:=M.submatrix (Prod.mk i) (Prod.mk j)) (B:=N.submatrix (Prod.mk i) (Prod.mk j)) (fun x y => he (i,x) (j,y))]
  simp only [Function.comp_apply]
  ring

theorem unsigned_formula (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {k : Index b → ℝ} (hk : ∀ x, 0 < k x) :
    (prices A pairAbs).permanent = (∏ x, p A x) * (pack (scaled A k)).permanent := by
  let l (x : Index b) := √(p A x) * k x
  let r (x : Index b) := √(p A x) / k x
  have he (x y : Index b) : weight A x y = l x * scaled A k x y * r y := by
    have hx := sqrt_pos.mpr (p_pos hp hu x)
    have hy := sqrt_pos.mpr (p_pos hp hu y)
    have h := hk x
    have h' := hk y
    rw [scaled,of_apply,w]
    unfold l r
    field_simp
  have h (x) : l x * r x = p A x := by
    dsimp [l,r]
    rw [mul_assoc,mul_div_cancel₀ _ (hk x).ne',Real.mul_self_sqrt (p_pos hp hu x).le]
  rw [← pack_weight,rescale he]
  simp_rw [h]

theorem physical_formula (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) :
    A.permanent.re = (∏ x, p A x) * exp (budget A) := by
  have h : 0 < ∏ x, p A x := Finset.prod_pos (fun _ _ => p_pos hp hu _)
  have he : budget A = log A.permanent.re - log (∏ x, p A x) := by
    rw [budget,valueLog,value_univ,reindex_split,
      Real.log_prod (fun i _ => (p_pos hp hu i).ne')]
    exact congrArg (log A.permanent.re - ·)
      (label.sum_comp (fun i => log (packetP (split A) i))).symm
  rw [he,exp_sub,exp_log (Balance.unit_positive hp hu),exp_log h,mul_div_cancel₀ _ h.ne']

end Duo
end Lieb
