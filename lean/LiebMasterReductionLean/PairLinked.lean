module

public import LiebMasterReductionLean.PairSquares
public import LiebMasterReductionLean.PairExclusion

/-! Joint deletion when the kernels agree on the block permutations.
Local permutations on the two sides may be correlated arbitrarily. -/
@[expose] public section
noncomputable section
open Equiv Matrix MulAction
open scoped Classical ComplexOrder
namespace Lieb.Reduction
variable {I J X Y G : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J] [Group G]

def SquareCover (m : G →* Perm I) (p : G →* Perm X) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (f : Perm X → W → Perm I),
    (∀ g : G, ∃ w, f (p g) w = m g) ∧
    ∀ A : Matrix I I ℂ, A.PosSemidef →
      ∑ x, (∑ w, ‖term A (f x w)‖)^2 ≤ A.permanent.re^2

theorem SquareCover.single (hs : SignedBlocks) (m : G →* Perm I) : SquareCover m m := by
  refine ⟨Unit,inferInstance,fun x _ => x,fun _ => ⟨(),rfl⟩,?_⟩
  intro A hp
  simpa using square_bound hs hp

theorem SquareCover.pairs {b : ℕ} (hb : 1 ≤ b)
    {m : G →* Perm I} {p : G →* Perm (Fin b)} {u : I ≃ Fin b × Fin 2}
    (he : ∀ g j, (u (m g j)).1 = p g (u j).1) : SquareCover m p := by
  refine ⟨Word 2 b,inferInstance,fun x w => u.symm.permCongr (prodShear x w),?_,?_⟩
  · intro g
    obtain ⟨τ,hτ⟩ := shear (u.permCongr (m g)) (p g) (fun j k => by
      rw [Equiv.permCongr_apply,he,u.apply_symm_apply])
    exact ⟨τ,by dsimp only; rw [← hτ,← Equiv.permCongr_symm,Equiv.symm_apply_apply]⟩
  intro A hp
  have h := pair_squares hb (hp.submatrix u.symm)
  rw [perm_reindex] at h
  refine le_trans ?_ h
  apply le_of_eq
  refine Finset.sum_congr rfl fun x _ => congrArg (· ^ 2) ?_
  unfold mass
  refine Finset.sum_congr rfl fun w _ => congrArg norm ?_
  simpa only [Equiv.symm_symm,← Equiv.permCongr_symm,Equiv.apply_symm_apply] using
    (term_reindex A u.symm (u.symm.permCongr (prodShear x w))).symm

theorem SquareCover.linked {m : G →* Perm I} {n : G →* Perm J}
    {p : G →* Perm X} {q : G →* Perm Y}
    (hm : SquareCover m p) (hn : SquareCover n q) (hk : p.ker = q.ker)
    {A : Matrix (I ⊕ J) (I ⊕ J) ℂ} (hp : A.PosSemidef) :
    VectorAt (joint m n).range A := by
  obtain ⟨U,_,f,hf,af⟩ := hm
  obtain ⟨V,_,r,hr,ar⟩ := hn
  let L := A.submatrix Sum.inl Sum.inl
  let R := A.submatrix Sum.inr Sum.inr
  have hl : L.PosSemidef := hp.submatrix _
  have hr' : R.PosSemidef := hp.submatrix _
  let F (x : Perm X) := ∑ w, ‖term L (f x w)‖
  let D (y : Perm Y) := ∑ w, ‖term R (r y w)‖
  choose t ht using p.rangeRestrict_surjective
  have pt (x : p.range) : p (t x) = x.val := congrArg Subtype.val (ht x)
  have iq : Function.Injective (fun x => q (t x)) := by
    intro x y h
    exact Subtype.ext ((pt x).symm.trans (((same_fibres hk _ _).mpr h).trans (pt y)))
  have hF : ∑ x : p.range, F x.val ^ 2 ≤ L.permanent.re ^ 2 := by
    refine le_trans ?_ (af L hl)
    exact Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have hD : ∑ x : p.range, D (q (t x)) ^ 2 ≤ R.permanent.re ^ 2 := by
    refine le_trans ?_ (ar R hr')
    exact Finset.sum_le_sum_of_injOn _ iq.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have hprod : ∑ x : p.range, F x.val * D (q (t x)) ≤ (L.permanent * R.permanent).re := by
    rw [← real_cast (permanent_nonneg hl),← real_cast (permanent_nonneg hr'),
      ← Complex.ofReal_mul,Complex.ofReal_re]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
      (mul_nonneg (Complex.nonneg_iff.mp (permanent_nonneg hl)).1
        (Complex.nonneg_iff.mp (permanent_nonneg hr')).1)
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : p.range => F x.val)
      (fun x => D (q (t x)))).trans
      (mul_le_mul hF hD (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  let eval (z : p.range × U × V) := sumCongr (f z.1.val z.2.1) (r (q (t z.1)) z.2.2)
  have hex (x : (joint m n).range) : ∃ z, eval z = x.val := by
    obtain ⟨g,hg⟩ := x.property
    obtain ⟨a,ha⟩ := hf g
    obtain ⟨c,hc⟩ := hr g
    refine ⟨(p.rangeRestrict g,a,c),?_⟩
    change sumCongr (f (p g) a) (r (q (t (p.rangeRestrict g))) c) = _
    rw [(same_fibres hk _ _).mp (show p (t (p.rangeRestrict g)) = p g from pt _),ha,hc]
    exact hg
  choose z hz using hex
  have iz : Function.Injective z := fun x y h => Subtype.ext
    ((hz x).symm.trans ((congrArg eval h).trans (hz y)))
  apply vector_of_absolute hp
  refine le_trans (b := ∑ w, ‖term A (eval w)‖) ?_ ?_
  · exact Finset.sum_le_sum_of_injOn z iz.injOn (Finset.subset_univ _)
      (fun x _ => by rw [hz]) (fun _ _ _ => norm_nonneg _)
  refine le_trans ?_ (hprod.trans (Complex.re_le_re (cut_sum hp)))
  simp only [Fintype.sum_prod_type,eval,term_sum,norm_mul,F,D,L,R,Finset.sum_mul]
  simp only [Finset.mul_sum,le_refl]

end Lieb.Reduction
