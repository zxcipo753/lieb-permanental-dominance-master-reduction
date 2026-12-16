module
public import LiebMasterReductionLean.BaseCost

/-! Every union of orbits in a remaining witness must have invariant
weights for which no base fits in one quarter of the total weight. -/
@[expose] public section
noncomputable section
open Equiv Matrix MulAction
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {T : Subgroup (Perm I)}

theorem expensive_of_excess {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hu : ∀ i, A i i = 1) (hm : A.permanent.re < ∑ g : T, ‖term A g.val‖) :
    ExpensiveBases T := by
  obtain ⟨u,hu',hr⟩ := fourth_capacity hp hu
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
  rw [← one_lt_div ha,Finset.sum_div] at hm
  refine BaseCost.separator (H := T) P hP hS (fun g => ‖term A g.val‖ / A.permanent.re) (fun _ => by positivity) ?_ hm
  intro g
  unfold P term
  rw [div_pow,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_div_distrib,
    Equiv.prod_comp g.val u,div_self (Finset.prod_pos fun i _ => hu' i).ne',mul_one,
    Finset.prod_pow,norm_prod]
  exact div_le_div_of_nonneg_left (by positivity) (Finset.prod_pos fun i _ => hR i) hr


theorem weighted_absolute {A : Matrix I I ℂ} (hp : A.PosSemidef)
    (hu : ∀ i, A i i = 1)
    (h : ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → (∀ (g : T) i, c (g.val i) = c i) →
      ∃ (k : ℕ) (b : Fin k → I), Determines T b ∧ 4 * ∑ j, c (b j) ≤ ∑ i, c i) :
    ∑ g : T, ‖term A g.val‖ ≤ A.permanent.re := by
  by_contra! hm
  obtain ⟨c,hc,hg,hl⟩ := expensive_of_excess hp hu hm
  obtain ⟨k,b,hb,hs⟩ := h c hc hg
  exact hs.not_gt (hl k b hb)

private theorem flexible {A : Matrix I I ℂ} (hp : A.PosSemidef) (hu : ∀ i, A i i = 1)
    : ∀ (d : DecidableEq I) (t : Fintype T),
    (@Matrix.permanent I d _ ℂ _ A).re < ∑ g ∈ @Finset.univ T t, ‖term A g.val‖ →
    ExpensiveBases T := by
  let d₀ : DecidableEq I := inferInstance
  let t₀ : Fintype T := inferInstance
  intro d t
  have ed : d = d₀ := Subsingleton.elim _ _
  have et : t = t₀ := Subsingleton.elim _ _
  subst d t
  exact expensive_of_excess hp hu

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

def JointTests (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ (s : Set (Fin n)), s.Nonempty →
    ∀ hs : ∀ (g : H) i, g.val i ∈ s ↔ i ∈ s, ExpensiveBases (action H s hs).range

theorem Witness.joint {χ : H → ℂ} {A : Square n} (h : Witness H χ A) : JointTests H := by
  intro s hn hs
  refine flexible (T := (action H s hs).range) (A := A.submatrix (Subtype.val : s → Fin n) Subtype.val)
    (h.psd.submatrix _) (fun i => h.unit i.val) inferInstance inferInstance ?_
  exact h.modulus s hn hs

def JointComparisons : Prop :=
  SignedBlocks → ∀ (n : ℕ) [NeZero n] (H : Subgroup (Perm (Fin n))), 6 ≤ n →
    UpperBelow n → (∀ K : Subgroup (Perm (Fin n)), K < H → Upper K) →
    OrbitRestrictions H → OrbitProfile H → BlockRestrictions H →
    PairRestrictions H → QuarterRestrictions H → LocalBaseTests H → JointTests H →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ H V), ρ.IsIrreducible → HomogeneousRestriction ρ →
      (∀ (N : Subgroup H) [N.Normal], IsMulCommutative N →
        ∀ i, (∀ j, ∃ x : N, x.val.val i = j) → N ≤ ρ.ker) →
      Crossing.Vanishing H ρ.character → ResidualAction H ρ →
      ∀ A : Square n, Witness H ρ.character A → immanant ρ.character A ≤ A.permanent

theorem residual_iff_joint : ResidualComparisons ↔ JointComparisons := by
  rw [residual_iff_local]
  constructor
  · intro h hb m _ K hn hd ho hr hp ha hq hu hl _
    exact h hb m K hn hd ho hr hp ha hq hu hl
  intro h hb m _ K hn hd ho hr hp ha hq hu hl V _ _ _ ρ hi hh hk hv ht A hw
  exact h hb m K hn hd ho hr hp ha hq hu hl hw.joint V ρ hi hh hk hv ht A hw

theorem master_iff_joint : EqualBlockReduction ↔ JointComparisons :=
  equalBlockReduction_iff_residual.trans residual_iff_joint

end Lieb.Reduction
