module

public import LiebMasterReductionLean.OrbitDichotomy
public import Mathlib.GroupTheory.Sylow

/-!
# Small quotients of a regular action

For a regular action, cosets give blocks of size equal to the subgroup order.
If the subgroup is normal, the action on blocks has order equal to its index.
The motion comparison therefore excludes all small nontrivial indices.
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem shear {a b : ℕ} (g : Perm (Fin b × Fin a)) (p : Perm (Fin b))
    (he : ∀ i j, (g (i,j)).1 = p i) :
    ∃ τ : Word a b, g = Equiv.prodShear p τ := by
  have hi (i : Fin b) : Function.Injective (fun j => (g (i,j)).2) := by
    intro j k hj
    have hu := g.injective (Prod.ext ((he i j).trans (he i k).symm) hj)
    exact congrArg Prod.snd hu
  refine ⟨fun i => Equiv.ofBijective _ (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨hi i,rfl⟩),?_⟩
  exact Perm.ext fun x => Prod.ext (he x.1 x.2) rfl

private theorem rest_card {b : ℕ} (T : Subgroup (Perm (Fin b))) :
    (Motion.rest T).card = Nat.card T - 1 := by
  rw [Motion.rest,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Nat.card_eq_fintype_card]

theorem Minimal.order_of_blocks (h : Minimal H) {a b : ℕ} (ha : 1 ≤ a)
    (u : I ≃ Fin b × Fin a) (p : H →* Perm (Fin b))
    (he : ∀ (g : H) (i : I), (u (g.val i)).1 = p g (u i).1)
    (hn : ∃ g, p g ≠ 1) : 1 + a < Nat.card p.range := by
  let e := (Equiv.sumEmpty _ Empty).trans u.symm
  have ht (g : H) : Transfer.Acts (e.symm.permCongr g.val) (p g) := by
    obtain ⟨τ,hτ⟩ := shear (u.permCongr g.val) (p g) (fun i j => by
      rw [Equiv.permCongr_apply,he,u.apply_symm_apply])
    refine ⟨τ,1,Perm.ext ?_⟩
    rintro (z|z)
    · exact congrArg (Sum.inl (β := Empty)) (DFunLike.congr_fun hτ z)
    · exact z.elim
  have h₁ := h.motion_obstruction ha e p ht hn
  by_contra! hc
  apply h₁.not_ge
  calc
    _ ≤ ∑ _g ∈ Motion.rest p.range, (a : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hx := Perm.two_le_card_supportFinset_of_ne_one (Motion.rest_ne hg)
      have h₂ : 1 ≤ (g.val.supportFinset.card+1)/3 := by omega
      apply inv_anti₀ (by exact_mod_cast ha : (0:ℝ) < a)
      unfold Motion.budget
      have hm := pow_le_pow_right₀ (by simp : (1:ℝ) ≤ 1+a) h₂
      linarith
    _ ≤ 1 := by
      rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (by exact_mod_cast ha),
        rest_card]
      exact_mod_cast (by omega : Nat.card p.range - 1 ≤ a)

theorem Minimal.regular_index (h : Minimal H) (e : I ≃ H)
    (he : ∀ g : H, ∀ i : I, e (g.val i) = g * e i)
    (N : Subgroup H) [N.Normal] (hn : 1 < Nat.card (H ⧸ N)) :
    1 + Nat.card N < Nat.card (H ⧸ N) := by
  let v : H ≃ (H ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
  let x := Fintype.equivFin (H ⧸ N)
  let y := Fintype.equivFin N
  let u := (e.trans v).trans (Equiv.prodCongr x y)
  let q := x.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (H ⧸ N) (H ⧸ N))
  let p := q.comp (QuotientGroup.mk' N)
  have hu (i : I) : (u i).1 = x (QuotientGroup.mk' N (e i)) := rfl
  have hp (g : H) (i : I) : (u (g.val i)).1 = p g (u i).1 := by
    rw [hu,hu,he,map_mul]
    change _ = x (QuotientGroup.mk' N g * x.symm (x _))
    rw [x.symm_apply_apply]
  have ht : ∃ g, p g ≠ 1 := by
    have : Nontrivial (H ⧸ N) := Finite.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨t,ht⟩ := exists_ne (1 : H ⧸ N)
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N t
    refine ⟨g,fun hg => ht ?_⟩
    have hh := DFunLike.congr_fun hg (x 1)
    change x (QuotientGroup.mk' N g * x.symm (x 1)) = x 1 at hh
    simpa using hh
  have hc : Nat.card p.range ≤ Nat.card (H ⧸ N) := by
    have hm : p.range = q.range := by
      ext z
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨QuotientGroup.mk' N g,rfl⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
        exact ⟨g,rfl⟩
    rw [hm]
    exact Nat.card_le_card_of_surjective _ q.rangeRestrict_surjective
  rw [Nat.card_eq_fintype_card (α := N)]
  exact (h.order_of_blocks Fintype.card_pos u p hp ht).trans_le hc

theorem Minimal.abelian_transitive [Nonempty I] (h : Minimal H) (ha : IsMulCommutative H) :
    ∀ i j : I, ∃ g : H, g.val i = j := by
  intro i j
  by_contra hj
  have hc : (orbit H i)ᶜ.Nonempty := ⟨j,hj⟩
  apply h.nonabelian_part ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i)
  apply isMulCommutative_iff.mpr
  rintro ⟨_,g,rfl⟩ ⟨_,k,rfl⟩
  apply Subtype.ext
  exact (map_mul _ _ _).symm.trans
    ((congrArg (orbitAction H i) (isMulCommutative_iff.mp ha g k)).trans (map_mul _ _ _))

theorem Minimal.abelian_regular [Nonempty I] (h : Minimal H) (ha : IsMulCommutative H)
    (i : I) : Function.Bijective (fun g : H => g.val i) := by
  have ht := h.abelian_transitive ha
  refine ⟨?_,ht i⟩
  intro g k hg
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨u,rfl⟩ := ht i j
  change (g*u).val i = (k*u).val i
  rw [isMulCommutative_iff.mp ha g u,isMulCommutative_iff.mp ha k u]
  exact congrArg u.val hg

theorem Minimal.abelian_degree [Nonempty I] (h : Minimal H) (ha : IsMulCommutative H) :
    Fintype.card I = 5 ∨ Fintype.card I = 7 := by
  let i : I := Classical.arbitrary I
  have ht := h.abelian_transitive ha
  have hb := h.abelian_regular ha i
  let e := (Equiv.ofBijective _ hb).symm
  have he (g : H) (j : I) : e (g.val j) = g * e j := by
    obtain ⟨k,rfl⟩ := e.symm.surjective j
    rw [e.apply_symm_apply]
    exact e.apply_symm_apply (g*k)
  have hlo := h.degree_ge_four
  have hhi : Fintype.card I ≤ 10 := by
    have ho : orbit H i = Set.univ := Set.eq_univ_of_forall (fun j => ht i j)
    have hh := h.abelian_orbit_size (orbit_invariant H i)
      (fun x y => by obtain ⟨g,hg⟩ := ht x.val y.val; exact ⟨g,Subtype.ext hg⟩)
      (fun g k => by
        change _ * _ = _ * _
        rw [← map_mul,← map_mul,isMulCommutative_iff.mp ha g k])
    simpa [ho] using hh
  have hn : Nat.card H = Fintype.card I := by
    rw [Nat.card_eq_fintype_card,Fintype.card_congr e]
  have ban (p k b : ℕ) (hp : Nat.Prime p) (hb : 1 < b) (hu : b ≤ 1 + p^k)
      (hc : Fintype.card I = b * p^k) : False := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨N,hN⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) (n := k) p
      (by rw [hn,hc]; exact dvd_mul_left _ _)
    have hh := N.card_eq_card_quotient_mul_card_subgroup
    rw [hn,hc,hN] at hh
    have hq := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hh
    have hbad := h.regular_index e he N (hq ▸ hb)
    rw [← hq,hN] at hbad
    exact hbad.not_ge hu
  interval_cases Fintype.card I
  · exact (ban 2 1 2 (by decide) (by decide) (by decide) rfl).elim
  · exact Or.inl rfl
  · exact (ban 3 1 2 (by decide) (by decide) (by decide) rfl).elim
  · exact Or.inr rfl
  · exact (ban 2 2 2 (by decide) (by decide) (by decide) rfl).elim
  · exact (ban 3 1 3 (by decide) (by decide) (by decide) rfl).elim
  · exact (ban 5 1 2 (by decide) (by decide) (by decide) rfl).elim

end Lieb.Reduction
