module

public import LiebMasterReductionLean.RotationKernel
public import LiebMasterReductionLean.BinaryKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

variable {U : Subgroup (Perm (Fin a))}

variable [Fintype J] [DecidableEq J] [NeZero b] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V} {A : Joint a b J}

theorem exclude_larger (hb : SignedBlocks)
    (hm : Minimal H) (hb' : 2 ≤ b)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : Movers c.top)
    (ha : a = 3 ∨ a = 4) : False := by
  apply hm.failure
  intro W _ _ _ σ hi A hp
  by_contra hf
  exact hf (c.signed_large h hb ha hm hs he ht hi hp
    (c.alternating_killed h ha hb' he hm hi hp hf))

theorem exclude_supported (hb : SignedBlocks)
    (hm : Minimal H) (hb' : 2 ≤ b)
    (hs : Function.Surjective ((c.project a).comp (Subgroup.inclusion h)))
    (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    (ht : Movers c.top)
    (ha : a = 2 ∨ a = 3 ∨ a = 4) (hc : TwoEnds.EdgeEntropy) : False := by
  rcases ha with rfl|h'
  · apply hm.failure
    intro W _ _ _ σ hi A hp
    exact c.binary_compare h hb hm hs he ht hi hp
      ((perm_le_modulus (determinant_kernel_psd (hp.submatrix _))).trans
        (Binary.determinant_of_entropy hc (hp.submatrix _)))
  exact c.exclude_larger h hb hm hb' hs he ht h'

end Components
end Lieb
