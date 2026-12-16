module
public import LiebMasterReductionLean.CyclicSix

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable {C : Type} [Group C] (r : C →* H) (hr : Function.Injective r)
    {N : Subgroup H} [N.Normal] {i : I} (hi : Function.Bijective fun x : N => x.val.val i)
    (hf : ∀ c, (r c).val i = i)

include hr hi hf in
omit [Fintype I] in
theorem regular_embedding :
    Function.Injective ((MulAut.conjNormal (H:=N)).comp r) := by
  apply (injective_iff_map_eq_one _).mpr
  intro c hc
  apply hr
  rw [map_one]
  apply Subtype.ext
  apply Perm.ext
  intro j
  obtain ⟨x,rfl⟩ := hi.2 j
  have he : MulAut.conjNormal (r c) x = x := DFunLike.congr_fun hc x
  have hh := congrArg (fun a : N => a.val.val i) he
  change (r c).val (x.val.val ((r c).val⁻¹ i)) = x.val.val i at hh
  rw [show (r c).val⁻¹ i = i from (r c).val.symm_apply_eq.mpr (hf c).symm] at hh
  exact hh

include hr hi hf in
theorem seven_stabilizer (h7 : Nat.card I = 7) :
    IsCyclic C ∧ Nat.card C ∣ 6 := by
  have hN : Nat.card N = 7 := (Nat.card_congr (Equiv.ofBijective _ hi)).trans h7
  have : Fact (Nat.card N).Prime := ⟨by rw [hN]; decide⟩
  have : IsCyclic N := isCyclic_of_prime_card rfl
  let e := (IsCyclic.mulAutMulEquiv N).symm
  have : IsCyclic (MulAut N) := isCyclic_of_surjective e e.surjective
  have he := regular_embedding r hr hi hf
  have hd := Subgroup.card_dvd_of_injective _ he
  rw [IsCyclic.card_mulAut,hN,show Nat.totient 7 = 6 by decide] at hd
  exact ⟨isCyclic_of_injective _ he,hd⟩

include hr hi hf in
omit [Fintype I] in
theorem extra_point [Finite C] [IsCyclic C] (hd : Nat.card C ∣ 6) :
    ∃ j : I, ∀ c, (r c).val j = j → c = 1 := by
  obtain ⟨x,hx⟩ := cyclic_six_free hd _ (regular_embedding r hr hi hf)
  refine ⟨x.val.val i,fun c h => hx c (hi.1 ?_)⟩
  change (r c).val (x.val.val ((r c).val⁻¹ i)) = x.val.val i
  rw [show (r c).val⁻¹ i = i from (r c).val.symm_apply_eq.mpr (hf c).symm]
  exact h

end Lieb.Reduction
