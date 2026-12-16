module
public import LiebMasterReductionLean.BinaryInformation

/-! A small binary kernel allows simultaneous reconstruction of the top and the signs. -/
@[expose] public section
noncomputable section
open Equiv MulAction
open scoped Classical
namespace Lieb.Reduction.Half
open SignCode PairTransport
variable {G : Type} [Group G] {b : ℕ} {p : G →* Perm (Fin b)} {s : G → Bits b}

theorem reconstruct [Finite G] (hb : 2 ≤ b) (hs : Signs p s)
    (ht : IsPreprimitive p.range (Fin b)) (ha : ¬ alternatingGroup (Fin b) ≤ p.range)
    (hc : Nat.card p.ker ^ 2 ≤ 2^b) :
    ∃ D : Finset (Fin b), 2*D.card ≤ b ∧
      ∀ x : G, (∀ j ∈ D, p x j = j ∧ s x j = 1) → p x = 1 ∧ s x = 1 := by
  by_cases hu : Uniform p s ⊤
  · obtain ⟨B,hB,hl⟩ := half ht ha
    rw [Fintype.card_fin] at hl
    obtain ⟨D,hsub,hsize,j,hj⟩ : ∃ D : Finset (Fin b), B ⊆ D ∧ 2*D.card ≤ b ∧ ∃ j, j ∈ D := by
      by_cases h : B.Nonempty
      · exact ⟨B,Finset.Subset.refl _,hl,h⟩
      let i : Fin b := ⟨0,by omega⟩
      exact ⟨{i},fun k hk => (h ⟨k,hk⟩).elim,by simpa using hb,i,Finset.mem_singleton_self _⟩
    refine ⟨D,hsize,?_⟩
    intro x hx
    have e := hB (p x) ⟨x,rfl⟩ (fun k hk => (hx k (hsub hk)).1)
    exact ⟨e,funext fun k => (hu _ (Subgroup.mem_top _) e k j).trans (hx j hj).2⟩
  let C := code p s hs ⊤
  obtain ⟨D,hD,hl⟩ := information C
  have hle : Nat.card C ≤ Nat.card p.ker := by
    let f : p.ker → C := fun x => ⟨s x.val,x.val,Subgroup.mem_top _,MonoidHom.mem_ker.mp x.property,rfl⟩
    apply Nat.card_le_card_of_surjective f
    rintro ⟨_,x,_,hx,rfl⟩
    exact ⟨⟨x,MonoidHom.mem_ker.mpr hx⟩,rfl⟩
  refine ⟨D,?_,?_⟩
  · have hpow := (Nat.pow_le_pow_left (hl.trans hle) 2).trans hc
    rw [← pow_mul] at hpow
    rw [Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  intro x hx
  have ep : p x = 1 := by
    apply Perm.ext
    intro i
    apply separate hs ht hu
    intro v hv
    obtain ⟨w,hw,he⟩ := shuffle hs hv (Subgroup.mem_top x)
    have eq : w = v := by
      apply mul_inv_eq_one.mp
      apply hD _ (C.mul_mem hw (C.inv_mem hv))
      intro j hj
      have e := he j
      rw [(hx j hj).1] at e
      rw [Pi.mul_apply,Pi.inv_apply,e,mul_inv_cancel]
    rw [← eq,he i,Perm.one_apply,eq]
  exact ⟨ep,hD _ ⟨x,Subgroup.mem_top _,ep,rfl⟩ (fun j hj => (hx j hj).2)⟩

end Lieb.Reduction.Half
