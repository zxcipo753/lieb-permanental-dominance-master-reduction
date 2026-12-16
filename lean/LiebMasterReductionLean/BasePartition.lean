module

public import LiebMasterReductionLean.SixBase

/-! A decomposition into k bases bounds the absolute sum by the
scaled row products of the entrywise k-th powers. -/
@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {k d : ℕ} {A : Matrix I I ℂ}

def BasePartition (H : Subgroup (Perm I)) (k d : ℕ) : Prop :=
  ∃ e : Fin k × Fin d ≃ I, ∀ i : Fin k, Determines H (fun j => e (i,j))

omit [Fintype I] [DecidableEq I] in
theorem SixPairCover.partition (h : SixPairCover H) : BasePartition H 4 3 := by
  obtain ⟨u,_,_,_,_,_,_,_,hb,_⟩ := h
  let a : Fin 4 ≃ Fin 2 × Fin 2 := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2*2)).symm
  let c : Fin 2 × Fin 3 ≃ Fin 6 := finProdFinEquiv
  let e := ((prodCongr a (Equiv.refl (Fin 3))).trans
    (prodAssoc (Fin 2) (Fin 2) (Fin 3))).trans
    ((prodComm (Fin 2) (Fin 2 × Fin 3)).trans (prodCongr c (Equiv.refl (Fin 2))))
  refine ⟨e.trans u.symm,fun i => hb _ ?_⟩
  intro j l he
  simp only [Equiv.trans_apply,u.apply_symm_apply] at he
  exact congrArg Prod.snd (c.injective (show c ((a i).2,j) = c ((a i).2,l) from he))

theorem BasePartition.average [NeZero k] (h : BasePartition H k d)
    (P : I → I → ℝ) (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (v : H → ℝ)
    (he : ∀ g, v g ^ k ≤ ∏ i, P i (g.val i)) : ∑ g, v g ≤ 1 := by
  obtain ⟨e,hb⟩ := h
  let w (g : H) (r : Fin k) := ∏ j, P (e (r,j)) (g.val (e (r,j)))
  have hw (g : H) (r : Fin k) : 0 ≤ w g r := Finset.prod_nonneg fun _ _ => hn _ _
  have hsum (r : Fin k) : ∑ g, w g r ≤ 1 := by
    let f (g : H) (j : Fin d) := g.val (e (r,j))
    have hi : Function.Injective f := hb r
    have hu : (∑ y : Fin d → I, ∏ j, P (e (r,j)) (y j)) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hs]
    refine le_trans ?_ hu.le
    exact Finset.sum_le_sum_of_injOn f hi.injOn (Finset.subset_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => Finset.prod_nonneg fun _ _ => hn _ _)
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hgm (g : H) : v g * k ≤ ∑ r, w g r := by
    have ha := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) (w g)
      (fun _ _ => by norm_num) (by simpa using hk) (fun r _ => hw g r)
    simp only [Real.rpow_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at ha
    rw [← le_div_iff₀ hk]
    refine le_trans ?_ ha
    have hp := Finset.prod_nonneg (s:=Finset.univ) (fun r _ => hw g r)
    apply le_of_pow_le_pow_left₀ (NeZero.ne k) (Real.rpow_nonneg hp _)
    rw [Real.rpow_inv_natCast_pow hp (NeZero.ne k)]
    refine (he g).trans_eq ?_
    rw [← Equiv.prod_comp e (fun i => P i (g.val i)),Fintype.prod_prod_type]
  apply le_of_mul_le_mul_right _ hk
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun g _ => hgm g).trans ?_
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s:=Finset.univ) fun r _ => hsum r)

theorem BasePartition.absolute [NeZero k] (h : BasePartition H k d)
    (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    (u : I → ℝ) (hu' : ∀ i, 0 < u i)
    (hcap : (∏ i, ∑ j, ‖A i j‖^k * (u j / u i)) ≤ A.permanent.re ^ k) :
    ∑ g : H, ‖term A g.val‖ ≤ A.permanent.re := by
  let R (i : I) := ∑ j, ‖A i j‖^k * (u j / u i)
  have hR (i : I) : 0 < R i := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (by positivity)
      (div_nonneg (hu' j).le (hu' i).le)) ⟨i,Finset.mem_univ _,?_⟩
    rw [hu,norm_one,one_pow,one_mul]
    exact div_pos (hu' i) (hu' i)
  let P (i j : I) := ‖A i j‖^k * (u j / u i) / R i
  have hP (i j : I) : 0 ≤ P i j := div_nonneg
    (mul_nonneg (by positivity) (div_nonneg (hu' j).le (hu' i).le)) (hR i).le
  have hS (i : I) : ∑ j, P i j = 1 := by
    unfold P
    rw [← Finset.sum_div]
    exact div_self (hR i).ne'
  have ha := lt_of_lt_of_le zero_lt_one (unit_perm_one hp hu)
  rw [← div_le_one ha,Finset.sum_div]
  refine h.average P hP hS _ ?_
  intro g
  unfold P term
  rw [div_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_div_distrib,
    Equiv.prod_comp g.val u,div_self (Finset.prod_pos fun i _ => hu' i).ne',mul_one,
    Finset.prod_pow,norm_prod]
  exact div_le_div_of_nonneg_left (by positivity) (Finset.prod_pos fun i _ => hR i) hcap

end Lieb.Reduction
