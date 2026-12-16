module

public import LiebMasterReductionLean.SignChoices
public import LiebMasterReductionLean.SignedAll

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

def pattern (g : c.liftGroup a) : Bits b :=
  fun i => Perm.sign (((c.coordinates a).symm g).2 i)

@[simp] theorem pattern_apply (g : G) (τ : Word a b) (i : Fin b) :
    c.pattern (c.coordinates a (g,τ)) i = Perm.sign (τ i) := by
  simp [pattern]

theorem pattern_product (g h : c.liftGroup a) (i : Fin b) :
    c.pattern (g*h) i = c.pattern g (c.top (c.project a h) i) * c.pattern h i := by
  obtain ⟨⟨u,τ⟩,rfl⟩ := (c.coordinates a).surjective g
  obtain ⟨⟨v,υ⟩,rfl⟩ := (c.coordinates a).surjective h
  simp only [coord_mul,pattern_apply,project_apply,map_mul]

theorem pattern_total (g : c.liftGroup a) : ∏ i, c.pattern g i = c.total a g := by
  obtain ⟨⟨u,τ⟩,rfl⟩ := (c.coordinates a).surjective g
  simp [total_apply]

variable {F : Type} [Group F] (l : F →* c.liftGroup a)

def kernelSigns : (c.project a |>.comp l).ker →* Bits b :=
  MonoidHom.mk' (fun g => c.pattern (l g.val)) (by
    intro g h
    have hh : c.project a (l h.val) = 1 := h.property
    funext i
    rw [Subgroup.coe_mul,map_mul,Pi.mul_apply,pattern_product,hh,map_one,Perm.one_apply])

theorem kernel_pattern (g : (c.project a |>.comp l).ker) :
    c.kernelSigns l g = c.pattern (l g.val) := rfl

theorem conjugate_pattern :
    Compatible ((c.top.comp (c.project a)).comp l) (c.kernelSigns l) := by
  intro g n i
  have hh : c.project a (l n.val) = 1 := n.property
  have he : (MulAut.conjNormal g n).val * g = g*n.val := by
    rw [MulAut.conjNormal_apply,inv_mul_cancel_right]
  have ht := congrArg (fun w => c.pattern (l w) i) he
  simp only [map_mul l,pattern_product,hh,map_one,Perm.one_apply] at ht
  rw [mul_comm (c.pattern (l g) i)] at ht
  exact mul_right_cancel ht

end Components
end Lieb
