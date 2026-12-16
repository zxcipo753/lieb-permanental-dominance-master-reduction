module

public import LiebMasterReductionLean.RegularTop

/-!
# Point stabilizers normally generate a least failure
-/

@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

theorem Minimal.orbit_nonabelian (h : Minimal H) (i : I) :
    ¬ IsMulCommutative (orbitAction H i).range := by
  by_cases hc : (orbit H i)ᶜ.Nonempty
  · exact h.nonabelian_part ⟨i,mem_orbit_self i⟩ hc (orbit_invariant H i)
  have : Nonempty I := ⟨i⟩
  intro ha
  apply h.nonabelian
  apply isMulCommutative_iff.mpr
  intro x y
  apply Subtype.ext
  apply Perm.ext
  intro j
  have hj : j ∈ orbit H i := by by_contra hn; exact hc ⟨j,hn⟩
  have he := isMulCommutative_iff.mp ha ((orbitAction H i).rangeRestrict x)
    ((orbitAction H i).rangeRestrict y)
  exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val he) ⟨j,hj⟩)

private theorem motion_size {a b : ℕ} (ha : 1 ≤ a) (hb : 1 < b)
    (h : (1+a)^((b+1)/3) < b) : b ≤ 10 ∧ (b = 4 ∨ a = 1) := by
  have bound (k : ℕ) (hk : 4 ≤ k) : 3*k+1 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have h₁ := (Nat.pow_le_pow_left (show 2 ≤ 1+a by omega) _).trans_lt h
  have h₂ : b ≤ 10 := by
    by_contra! hn
    have := bound ((b+1)/3) (by omega)
    omega
  refine ⟨h₂,?_⟩
  by_contra! hn
  have h₃ := (Nat.pow_le_pow_left (show 3 ≤ 1+a by omega) _).trans_lt h
  interval_cases b <;> norm_num at h₃
  omega

private theorem small_group {T : Type} [Group T] [Finite T]
    (hh : 1 < Nat.card T) (hb : Nat.card T ≤ 10) :
    (∃ M : Subgroup T, M.index = 2) ∨ (Nat.card T ≠ 4 ∧ IsMulCommutative T) := by
  have aux (p k : ℕ) (hp : Nat.Prime p) (he : Nat.card T = 2 * p^k) :
      ∃ M : Subgroup T, M.index = 2 := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨M,hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := T) (n := k) p
      (by rw [he]; exact dvd_mul_left _ _)
    refine ⟨M, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) ?_⟩
    rw [← hM,M.card_mul_index,he,hM,mul_comm]
  by_cases h : Nat.Prime (Nat.card T)
  · have : Fact (Nat.card T).Prime := ⟨h⟩
    have : IsCyclic T := isCyclic_of_card_dvd_prime (p := Nat.card T) dvd_rfl
    exact Or.inr ⟨fun he => (by rw [he] at h; exact (by decide : ¬Nat.Prime 4) h),
      inferInstance⟩
  generalize he : Nat.card T = d at *
  interval_cases d
  · exact False.elim (h (by decide))
  · exact False.elim (h (by decide))
  · exact Or.inl (aux 2 1 (by decide) (by decide))
  · exact False.elim (h (by decide))
  · exact Or.inl (aux 3 1 (by decide) (by decide))
  · exact False.elim (h (by decide))
  · exact Or.inl (aux 2 2 (by decide) (by decide))
  · exact Or.inr ⟨by decide,IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3)
      (by rw [he]; decide)⟩
  · exact Or.inl (aux 5 1 (by decide) (by decide))

theorem Minimal.normal_over_stabilizer (h : Minimal H) (i : I) (N : Subgroup H) [N.Normal]
    (hs : stabilizer H i ≤ N) : N = ⊤ := by
  by_contra hn
  have hb := N.one_lt_index_of_ne_top hn
  have hm := motion_size (show 1 ≤ (stabilizer H i).relIndex N from Nat.card_pos) hb
    (h.normal_budget i N hs hn)
  rcases small_group (T := H ⧸ N) hb hm.1 with ⟨M,hM⟩ | ⟨h₁,h₂⟩
  · let L := M.comap (QuotientGroup.mk' N)
    have hl : L.index = 2 := (M.index_comap_of_surjective
      (QuotientGroup.mk'_surjective N)).trans hM
    have : L.Normal := L.normal_of_index_eq_two hl
    have he : N ≤ L := by
      intro g hg
      change (g : H ⧸ N) ∈ M
      rw [(QuotientGroup.eq_one_iff g).mpr hg]
      exact M.one_mem
    have hu := h.normal_budget i L (hs.trans he) (fun he => by
      rw [he,Subgroup.index_top] at hl; contradiction)
    rw [hl] at hu
    have ht : 0 < (stabilizer H i).relIndex L := Nat.card_pos
    norm_num at hu
    omega
  have he := Subgroup.relIndex_eq_one.mp (hm.2.resolve_left h₁)
  apply h.orbit_nonabelian i
  apply isMulCommutative_iff.mpr
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
  apply Subtype.ext
  change orbitAction H i x * orbitAction H i y = orbitAction H i y * orbitAction H i x
  rw [← map_mul,← map_mul]
  apply Perm.ext
  rintro ⟨_,z,rfl⟩
  apply Subtype.ext
  change (x*y) • (z • i) = (y*x) • (z • i)
  rw [← mul_smul,← mul_smul]
  apply (inv_smul_eq_iff.mp ?_).symm
  rw [← mul_smul]
  apply (MulAction.mem_stabilizer_iff.mp (he ?_))
  apply (QuotientGroup.eq_one_iff _).mp
  simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  rw [isMulCommutative_iff.mp h₂ (x : H ⧸ N) (y : H ⧸ N),inv_mul_cancel]

theorem Minimal.orbit_not_nilpotent (h : Minimal H) (i : I) :
    ¬ Group.IsNilpotent (orbitAction H i).range := by
  intro hn
  let p := (orbitAction H i).rangeRestrict
  let j : orbit H i := ⟨i,mem_orbit_self i⟩
  let S := stabilizer (orbitAction H i).range j
  have hs : S ≠ ⊤ := by
    obtain ⟨g,hg⟩ := h.moved i
    intro he
    have ht : p g ∈ S := he.symm ▸ Subgroup.mem_top _
    exact hg (congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp ht))
  obtain ⟨M,hm,hle⟩ := (eq_top_or_exists_le_coatom S).resolve_left hs
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hm
  have ht := h.normal_over_stabilizer i (M.comap p) (fun g hg => hle
    (show p g ∈ S from MulAction.mem_stabilizer_iff.mpr
      (Subtype.ext (MulAction.mem_stabilizer_iff.mp hg))))
  apply hm.1
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := (orbitAction H i).rangeRestrict_surjective x
  exact show g ∈ M.comap p from ht.symm ▸ Subgroup.mem_top _

end Lieb.Reduction
