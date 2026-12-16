module

public import LiebMasterReductionLean.SixthPower

/-!
# Small permutation bases

The translates of a base determine a group element by its values on a
small set of rows. Averaging their product probabilities bounds the sum of
absolute permutation terms.
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}
  {k : ℕ} {b : Fin k → I}

def Determines (H : Subgroup (Perm I)) (b : Fin k → I) : Prop :=
  Function.Injective fun g : H => fun r => g.val (b r)

namespace BaseBound

private theorem prob_sum (hb : Determines H b) (P : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1) (x : H) :
    ∑ g : H, ∏ r, P (x.val (b r)) (g.val (x.val (b r))) ≤ 1 := by
  let f (g : H) := fun r => g.val (x.val (b r))
  have hi : Function.Injective f := fun g h he => mul_right_cancel
    (show g * x = h * x from hb he)
  have he : (∑ y : Fin k → I, ∏ r, P (x.val (b r)) (y r)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hs]
  refine le_trans ?_ he.le
  exact Finset.sum_le_sum_of_injOn f hi.injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => Finset.prod_nonneg fun _ _ => hn _ _)

private theorem translate_prod (ht : ∀ i j : I, ∃ g : H, g.val i = j)
    (p : I → ℝ) (i : I) :
    (∏ x : H, p (x.val i)) ^ Fintype.card I = (∏ i, p i) ^ Fintype.card H := by
  have h (j : I) : (∏ x : H, p (x.val i)) = ∏ x : H, p (x.val j) := by
    obtain ⟨y,rfl⟩ := ht i j
    exact (Equiv.prod_comp (Equiv.mulRight y) fun x : H => p (x.val i)).symm
  calc
    _ = ∏ j : I, ∏ x : H, p (x.val j) := by
      simp_rw [← h, Finset.prod_const, Finset.card_univ]
    _ = _ := by
      rw [Finset.prod_comm]
      simp_rw [fun x : H => Equiv.prod_comp x.val p,Finset.prod_const,Finset.card_univ]

private theorem prod_bound [Nonempty I] (ht : ∀ i j : I, ∃ g : H, g.val i = j)
    (hk : 16*k ≤ 3*Fintype.card I) (b : Fin k → I) (p : I → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) {v : ℝ} (hv : 0 ≤ v)
    (he : v ^ 16 ≤ (∏ i, p i)^3) :
    v ^ Fintype.card H ≤ ∏ x : H, ∏ r, p (x.val (b r)) := by
  apply le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := I))
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hn _)
  rw [Finset.prod_comm,← Finset.prod_pow]
  simp_rw [translate_prod ht p,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0)
    (pow_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => hn i) _) _)
  rw [← pow_mul,mul_comm (Fintype.card I)]
  have hv1 : v ≤ 1 := le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) zero_le_one
    (by rw [one_pow]; exact he.trans (pow_le_one₀ (Finset.prod_nonneg fun _ _ => hn _) (Finset.prod_le_one₀ (fun _ _ => hn _) (fun _ _ => hu _))))
  calc
    _ ≤ (v ^ Fintype.card H) ^ (16*k) :=
      pow_le_pow_of_le_one (pow_nonneg hv _) (pow_le_one₀ hv hv1) hk
    _ = ((v ^ 16) ^ Fintype.card H) ^ k := by rw [pow_mul,pow_right_comm v (Fintype.card H) 16]
    _ ≤ (((∏ i, p i)^3)^Fintype.card H)^k :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he _) _
    _ = _ := by rw [pow_right_comm (∏ i, p i) 3,pow_right_comm _ 3 k]

private theorem average {X : Type} [Fintype X] [Nonempty X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) {v : ℝ} (he : v ^ Fintype.card X ≤ ∏ x, w x) :
    v * Fintype.card X ≤ ∑ x, w x := by
  have hp : 0 < (Fintype.card X : ℝ) := by positivity
  have ha := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) w
    (fun _ _ => by norm_num) (by simpa using hp) (fun x _ => hw x)
  simp only [Real.rpow_one,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ha
  have hn := Finset.prod_nonneg (s := Finset.univ) fun x _ => hw x
  rw [← le_div_iff₀ hp]
  refine le_trans ?_ ha
  apply le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := X)) (Real.rpow_nonneg hn _)
  rwa [Real.rpow_inv_natCast_pow hn Fintype.card_ne_zero]

theorem comparison [Nonempty I] (ht : ∀ i j : I, ∃ g : H, g.val i = j)
    (hb : Determines H b) (hk : 16*k ≤ 3*Fintype.card I) (P : I → I → ℝ)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (v : H → ℝ) (hv : ∀ g, 0 ≤ v g) (he : ∀ g, v g ^ 16 ≤ (∏ i, P i (g.val i))^3) :
    ∑ g, v g ≤ 1 := by
  let w (g x : H) := ∏ r, P (x.val (b r)) (g.val (x.val (b r)))
  have hh (g : H) : v g * Fintype.card H ≤ ∑ x, w g x := by
    apply average _ (fun _ => Finset.prod_nonneg fun _ _ => hn _ _)
    refine prod_bound ht hk b (fun i => P i (g.val i)) (fun _ => hn _ _) ?_ (hv g) (he g)
    intro i
    exact (Finset.single_le_sum (f := P i) (fun j _ => hn _ _) (Finset.mem_univ (g.val i))).trans_eq (hs i)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card H : ℝ))
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun g _ => hh g).trans ?_
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun x _ => prob_sum hb P hn hs x)

variable [Nonempty I] {A : Matrix I I ℂ}

theorem absolute (ht : ∀ i j : I, ∃ g : H, g.val i = j)
    (hb : Determines H b) (hk : 16*k ≤ 3*Fintype.card I)
    (hp : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    ∑ g : H, ‖term A g.val‖ ≤ A.permanent.re := by
  obtain ⟨u,hu',hr⟩ := balanced_four hp hu
  let R (i : I) := ∑ j, ‖A i j‖^4 * (u j / u i)
  have hR (i : I) : 0 < R i := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (by positivity) (div_nonneg (hu' j).le (hu' i).le)) ⟨i, Finset.mem_univ _,?_⟩
    rw [hu,norm_one,one_pow,one_mul]
    exact div_pos (hu' i) (hu' i)
  let P (i j : I) := ‖A i j‖^4 * (u j / u i) / R i
  have hP (i j : I) : 0 ≤ P i j := div_nonneg
    (mul_nonneg (by positivity) (div_nonneg (hu' j).le (hu' i).le)) (hR i).le
  have hS (i : I) : ∑ j, P i j = 1 := by
    unfold P
    rw [← Finset.sum_div]
    exact div_self (hR i).ne'
  have ha := lt_of_lt_of_le zero_lt_one (unit_perm_one hp hu)
  rw [← div_le_one ha,Finset.sum_div]
  refine comparison ht hb hk P hP hS _ (fun _ => by positivity) ?_
  intro g
  unfold P term
  rw [div_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_div_distrib,
    Equiv.prod_comp g.val u,div_self (Finset.prod_pos fun i _ => hu' i).ne',mul_one,
    Finset.prod_pow,norm_prod,div_pow,← pow_mul]
  have hh : (∏ i, ‖A i (g.val i)‖) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    have hej := psd_edge hp i (g.val i)
    rw [hu,hu,Complex.one_re,one_mul] at hej
    nlinarith
  refine div_le_div₀ (by positivity) ?_
    (pow_pos (Finset.prod_pos fun i _ => hR i) _) hr
  exact pow_le_pow_of_le_one (Finset.prod_nonneg fun _ _ => norm_nonneg _) hh (by decide)

theorem vector (ht : ∀ i j : I, ∃ g : H, g.val i = j)
    (hb : Determines H b) (hk : 16*k ≤ 3*Fintype.card I)
    (hp : A.PosSemidef) : VectorAt H A := by
  obtain ⟨B,f,hb',hu,_,he⟩ := normalize_all hp
  have ht' := absolute ht hb hk hb' hu
  have hh (g : H) : term A g.val = (↑((∏ i, f i)^2 : ℝ) : ℂ) * term B g.val := by
    rw [term,scaled_term (fun i => (f i:ℂ)) (fun i => (f i:ℂ)) he,
      Complex.ofReal_pow,Complex.ofReal_prod,sq]
    rfl
  apply vector_of_absolute hp
  simp only [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (∏ i, f i)),
    ← Finset.mul_sum,normalized_permanent he,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left ht' (sq_nonneg _)

end BaseBound

open MulAction

theorem Minimal.large_base [Nonempty I] (h : Minimal H)
    (ht : ∀ i j : I, ∃ g : H, g.val i = j) (hb : Determines H b) :
    3*Fintype.card I < 16*k := by
  by_contra! hk
  apply h.failure
  intro W _ _ _ σ _ A hp
  exact (of_vector σ hp (BaseBound.vector ht hb hk hp)).2

omit [Fintype I] [DecidableEq I] in
theorem orbit_transitive (H : Subgroup (Perm I)) (i : I) (x y : orbit H i) :
    ∃ g : (orbitAction H i).range, g.val x = y := by
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb⟩ := y.property
  refine ⟨(orbitAction H i).rangeRestrict (b * a⁻¹),Subtype.ext ?_⟩
  change (b * a⁻¹) • x.val = y.val
  rw [← ha,mul_smul,inv_smul_smul]
  exact hb

theorem Minimal.large_orbit_base (h : Minimal H) (i : I) {b : Fin k → orbit H i}
    (hb : Determines (orbitAction H i).range b) : 3*Fintype.card (orbit H i) < 16*k := by
  by_contra! hk
  have : Nonempty (orbit H i) := ⟨⟨i,mem_orbit_self i⟩⟩
  exact h.no_vector_set _ ⟨i,mem_orbit_self i⟩ (orbit_invariant H i)
    (fun _ hp => BaseBound.vector (orbit_transitive H i) hb hk hp)

end Lieb.Reduction
