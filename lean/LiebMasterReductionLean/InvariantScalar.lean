module

public import LiebMasterReductionLean.CentralScalar

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


open Module
namespace Inertia
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)

variable {N : Subgroup G} [N.Normal]

omit [FiniteDimensional ℂ V] in
theorem scalar_character [Nontrivial V]
    (hs : ∀ n : N, ∃ c : ℂ, ρ n.val = c • (1 : End ℂ V)) :
    ∃ ξ : N →* ℂ, (∀ n : N, ρ n.val = ξ n • (1 : End ℂ V)) ∧
      (∀ g : G, ∀ n : N, ξ (MulAut.conjNormal g n) = ξ n) := by
  choose c hc using hs
  have hinj {x y : ℂ} (h : x • (1 : End ℂ V) = y • (1 : End ℂ V)) : x = y := by
    have e : (x-y) • (1 : End ℂ V) = 0 := by rw [sub_smul,h,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right one_ne_zero)
  let ξ : N →* ℂ :=
    { toFun := c
      map_one' := hinj (by rw [← hc,Subgroup.coe_one,map_one,one_smul])
      map_mul' := by
        intro n m
        apply hinj
        rw [← hc,Subgroup.coe_mul,map_mul,hc n,hc m,smul_mul_assoc,one_mul,smul_smul] }
  refine ⟨ξ,hc,fun g n => ?_⟩
  change c _ = c _
  apply hinj
  rw [← hc,MulAut.conjNormal_apply,map_mul,map_mul,hc n,mul_smul_comm,mul_one,
    smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]

end Inertia
end Lieb
