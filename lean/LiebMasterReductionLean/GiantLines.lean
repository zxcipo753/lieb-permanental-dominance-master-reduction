module

public import LiebMasterReductionLean.OrbitGeneration
public import LiebMasterReductionLean.QuartetPrice
public import LiebMasterReductionLean.SignChoices

/-!
# Linear characters of the natural symmetric and alternating actions
-/

@[expose] public section
noncomputable section
open Equiv Matrix Module
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ}

theorem even_terms (A : Square n) :
    lineSum (1 : alternatingGroup (Fin n) →* ℂ) A = (A.permanent + A.det)/2 := by
  simp only [lineSum,MonoidHom.one_apply,one_mul]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ alternatingGroup (Fin n)))
    (by intro g; simp : ∀ g, g ∈ Finset.univ.filter (· ∈ alternatingGroup (Fin n)) ↔
      g ∈ alternatingGroup (Fin n)) (term A),Finset.sum_filter,perm_rows,
    ← det_transpose A,det_apply',← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (if g ∈ alternatingGroup (Fin n) then term A g else 0) =
    (term A g + ((Perm.sign g : ℤ) : ℂ) * term A g) / 2
  rcases Int.units_eq_one_or (Perm.sign g) with h|h
  · rw [ite_eq_left (show g ∈ alternatingGroup (Fin n) from h),h]; simp
  · have hn : g ∉ alternatingGroup (Fin n) := by change Perm.sign g ≠ 1; rw [h]; decide
    rw [ite_eq_right hn,h]; simp

theorem trivial_even_le {A : Square n} (hp : A.PosSemidef) :
    lineSum (1 : alternatingGroup (Fin n) →* ℂ) A ≤ A.permanent := by
  obtain ⟨hd,hp'⟩ := diagonal_sandwich hp
  rw [even_terms,div_le_iff₀ (by norm_num : (0:ℂ) < 2),mul_two]
  exact add_le_add le_rfl (hd.trans hp')

theorem full_line_le {A : Square n} (hp : A.PosSemidef)
    (χ : (⊤ : Subgroup (Perm (Fin n))) →* ℂ) : lineSum χ A ≤ A.permanent := by
  let ψ := χ.comp (Subgroup.topEquiv.symm.toMonoidHom)
  have he : lineSum χ A = ∑ g, ψ g * term A g :=
    Equiv.sum_comp Subgroup.topEquiv.toEquiv (fun g => ψ g * term A g)
  rw [he]
  by_cases ht : ∀ g, ψ g = 1
  · simp only [ht,one_mul,perm_rows,term,le_refl]
  push Not at ht
  obtain ⟨x,hx⟩ := ht
  have hswap (g : Perm (Fin n)) (hg : g.IsSwap) : ψ g = -1 := by
    have h₂ : ψ g ^ 2 = 1 := by
      obtain ⟨a,b,_,rfl⟩ := hg
      rw [sq,← map_mul,swap_mul_self,map_one]
    apply (sq_eq_one_iff.mp h₂).resolve_left
    intro hh
    obtain ⟨a,b,hab,rfl⟩ := hg
    have ha (u : Perm (Fin n)) (hu : u.IsSwap) : ψ u = 1 := by
      obtain ⟨c,d,hcd,rfl⟩ := hu
      exact (isConj_iff_eq.mp (ψ.map_isConj (Perm.isConj_swap hcd hab))).trans hh
    obtain ⟨l,hl,hl'⟩ := (Perm.truncSwapFactors x).out
    apply hx
    rw [← hl,← List.prod_hom]
    exact List.prod_eq_one (by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
      exact ha u (hl' u hu))
  have hψ : ψ = signCast.comp Perm.sign := by
    ext g
    obtain ⟨l,hl,hl'⟩ := (Perm.truncSwapFactors g).out
    rw [← hl,← List.prod_hom,← List.prod_hom]
    apply congrArg List.prod
    apply List.map_congr_left
    intro u hu
    rw [hswap u (hl' u hu),MonoidHom.comp_apply,(hl' u hu).sign_eq]
    simp [signCast]
  obtain ⟨hd,hp'⟩ := diagonal_sandwich hp
  rw [hψ]
  exact (congrFun (entry_sign (a:=n)) A).trans_le (hd.trans hp')

theorem giant_dichotomy {I : Type} [DecidableEq I] [Fintype I] [Nontrivial I]
    {H : Subgroup (Perm I)} (ha : alternatingGroup I ≤ H) :
    H = alternatingGroup I ∨ H = ⊤ := by
  rcases ha.eq_or_lt with he|hlt
  · exact Or.inl he.symm
  exact Or.inr ((Subgroup.isCoatom_of_index_prime
    (show (alternatingGroup I).index.Prime by rw [alternatingGroup.index_eq_two]; decide)).2 _ hlt)

theorem giant_line_le (hn : 4 ≤ n) {H : Subgroup (Perm (Fin n))}
    (ha : alternatingGroup (Fin n) ≤ H) {A : Square n} (hp : A.PosSemidef)
    (χ : H →* ℂ) : lineSum χ A ≤ A.permanent := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rcases giant_dichotomy ha with rfl|rfl
  · by_cases ht : χ = 1
    · rw [ht]; exact trivial_even_le hp
    rcases hn.eq_or_lt with rfl | h5
    · have h := immanant_nonneg (lineRep χ) hp
      rw [line_character,immanant,map_one,inv_one,one_mul] at h
      exact Complex.le_def.mpr ⟨Quartet.ordinary hp ht,
        (Complex.nonneg_iff.mp h).2.symm.trans (Complex.nonneg_iff.mp (permanent_nonneg hp)).2⟩
    apply False.elim
    apply ht
    have hk : commutator (alternatingGroup (Fin n)) ≤ χ.toHomUnits.ker := by
      rw [← Subgroup.map_eq_bot_iff,map_commutator_eq]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun x _ y _ => mul_comm _ _
    rw [commutator_alternatingGroup_eq_top (by simp; omega : 5 ≤ Nat.card (Fin n))] at hk
    exact MonoidHom.ext fun g =>
      congrArg Units.val (MonoidHom.mem_ker.mp (hk (Subgroup.mem_top g)))
  · exact full_line_le hp χ

end Lieb.Reduction
