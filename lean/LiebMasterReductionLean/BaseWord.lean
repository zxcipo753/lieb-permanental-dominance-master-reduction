module

public import LiebMasterReductionLean.SupportedSigns

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

def baseWord (a : ℕ) [NeZero a] : Word a b →* c.liftGroup a :=
  MonoidHom.mk' (fun τ => c.coordinates a (1,τ)) (by
    intro τ υ
    simp only [coord_mul,one_mul,map_one,Perm.one_apply]
    rfl)

theorem baseWord_apply (τ : Word a b) :
    c.baseWord a τ = c.coordinates a (1,τ) := rfl

theorem base_injective : Function.Injective (c.baseWord a) := by
  intro τ υ e
  exact congrArg Prod.snd ((c.coordinates a).injective e)

theorem conjugate_base {U : Subgroup (Perm (Fin a))} [U.Normal]
    (τ : Word a b) (hτ : ∀ i, τ i ∈ U) (g : c.liftGroup a) :
    ∃ υ : Word a b, (∀ i, υ i ∈ U) ∧ c.baseWord a υ = g * c.baseWord a τ * g⁻¹ := by
  obtain ⟨⟨k,w⟩,rfl⟩ := (c.coordinates a).surjective g
  let υ : Word a b := fun i =>
    let j := (c.top k).symm i
    w j * τ j * (w j)⁻¹
  refine ⟨υ,fun i => Subgroup.Normal.conj_mem _ (hτ _) _,?_⟩
  apply mul_right_cancel (b:=c.coordinates a (k,w))
  simp only [inv_mul_cancel_right,baseWord_apply,coord_mul,one_mul,mul_one,map_one,Perm.one_apply]
  congr 2
  funext i
  simp [υ]

end Components
end Lieb
