module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.IndexNormal

/-!
# Factoring a quotient through one orbit image

A quotient with no commuting pair of nontrivial normal subgroups factors
through one coordinate of any faithful finite family of actions. The proof
also works if the joint kernel is merely killed by the quotient.
-/

@[expose] public section
open Equiv
namespace Lieb.Reduction

variable {G T : Type} [Group G] [Group T]

def NoCommutingNormals (T : Type) [Group T] : Prop :=
  ∀ (A B : Subgroup T), A.Normal → B.Normal →
    (∀ a ∈ A, ∀ b ∈ B, Commute a b) → A = ⊥ ∨ B = ⊥

theorem kernel_inf (f : G →* T) (hf : Function.Surjective f)
    (ht : NoCommutingNormals T) (A B : Subgroup G) (ha : A.Normal) (hb : B.Normal)
    (hk : A ⊓ B ≤ f.ker) : A ≤ f.ker ∨ B ≤ f.ker := by
  rw [← Subgroup.map_eq_bot_iff, ← Subgroup.map_eq_bot_iff]
  apply ht _ _ (ha.map f hf) (hb.map f hf)
  rintro _ ⟨a,h₁,rfl⟩ _ ⟨b,h₂,rfl⟩
  have hx : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := by
    constructor
    · rw [mul_assoc, mul_assoc, ← mul_assoc b]
      exact A.mul_mem h₁ (ha.conj_mem _ (A.inv_mem h₁) b)
    · exact B.mul_mem (hb.conj_mem _ h₂ a) (B.inv_mem h₂)
  have he := MonoidHom.mem_ker.mp (hk hx)
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
  exact he

private theorem inf_normal {ι : Type} (N : ι → Subgroup G) (hn : ∀ i, (N i).Normal)
    (s : Finset ι) : (s.inf N).Normal := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; infer_instance
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    have := hn i
    infer_instance

theorem kernel_finset [Nontrivial T] (f : G →* T) (hf : Function.Surjective f)
    (ht : NoCommutingNormals T) {ι : Type} (N : ι → Subgroup G) (hn : ∀ i, (N i).Normal)
    (s : Finset ι) (hk : s.inf N ≤ f.ker) : ∃ i ∈ s, N i ≤ f.ker := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at hk
    obtain ⟨x,hx⟩ := exists_ne (1 : T)
    obtain ⟨y,rfl⟩ := hf x
    exact False.elim (hx (MonoidHom.mem_ker.mp (hk (Subgroup.mem_top y))))
  | @insert i s hi ih =>
    rw [Finset.inf_insert] at hk
    rcases kernel_inf f hf ht _ _ (hn i) (inf_normal N hn s) hk with h | h
    · exact ⟨i, Finset.mem_insert_self .., h⟩
    obtain ⟨j,hj,hk'⟩ := ih h
    exact ⟨j,Finset.mem_insert_of_mem hj,hk'⟩

/-- The coordinate actions need not be surjective onto their ambient groups. -/
theorem factor_coordinate [Nontrivial T] {ι : Type} [Fintype ι]
    {K : ι → Type} [∀ i, Group (K i)] (p : ∀ i, G →* K i)
    (f : G →* T) (hf : Function.Surjective f) (ht : NoCommutingNormals T)
    (hk : ∀ g, (∀ i, p i g = 1) → f g = 1) :
    ∃ i, ∃ q : (p i).range →* T, Function.Surjective q ∧ q.comp (p i).rangeRestrict = f := by
  have h : Finset.univ.inf (fun i => (p i).ker) ≤ f.ker := by
    intro g hg
    exact hk g (fun i => Finset.inf_le (f := fun i => (p i).ker) (Finset.mem_univ i) hg)
  obtain ⟨i,_,hi⟩ := kernel_finset f hf ht _ (fun _ => inferInstance) _ h
  have hr : (p i).rangeRestrict.ker ≤ f.ker := by rwa [MonoidHom.ker_rangeRestrict]
  let q := MonoidHom.liftOfSurjective _ (p i).rangeRestrict_surjective ⟨f,hr⟩
  have he : q.comp (p i).rangeRestrict = f := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨i,q,?_,he⟩
  intro t
  obtain ⟨g,rfl⟩ := hf t
  exact ⟨_, DFunLike.congr_fun he g⟩

variable {I : Type} [Fintype I] [DecidableEq I]

theorem alternating_no_commuting (hn : 5 ≤ Nat.card I) :
    NoCommutingNormals (alternatingGroup I) := by
  intro A B ha hb hc
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hn (N := A) with h|rfl
  · exact Or.inl h
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hn (N := B) with h|rfl
  · exact Or.inr h
  have hh : IsMulCommutative (alternatingGroup I) :=
    isMulCommutative_iff.mpr fun a b => hc a (Subgroup.mem_top _) b (Subgroup.mem_top _)
  have := alternatingGroup.isMulCommutative_iff_card_le_three.mp hh
  omega

theorem symmetric_no_commuting (hn : 5 ≤ Nat.card I) : NoCommutingNormals (Perm I) := by
  intro A B ha hb hc
  by_contra! h
  have hA := Perm.alternatingGroup_le_of_normal hn ((Subgroup.nontrivial_iff_ne_bot A).mpr h.1)
  have hB := Perm.alternatingGroup_le_of_normal hn ((Subgroup.nontrivial_iff_ne_bot B).mpr h.2)
  have hh : IsMulCommutative (alternatingGroup I) :=
    isMulCommutative_iff.mpr fun a b =>
      Subtype.ext (hc a.val (hA a.property) b.val (hB b.property))
  have := alternatingGroup.isMulCommutative_iff_card_le_three.mp hh
  omega

end Lieb.Reduction
