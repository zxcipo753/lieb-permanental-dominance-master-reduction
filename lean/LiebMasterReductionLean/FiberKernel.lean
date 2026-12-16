module

public import LiebMasterReductionLean.Convolution

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {G I J : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

theorem kernel_sum (p : G →* Perm I) (f : G → ℂ) :
    (∑ g, if p g = 1 then f g else 0) = ∑ k : p.ker, f k.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p:=fun g => g ∈ p.ker)
    (fun g => by simp only [Finset.mem_filter,Finset.mem_univ,true_and,MonoidHom.mem_ker]) f

def residual (p : G →* Perm I) (q : G →* Perm J) := q.comp p.ker.subtype

omit [Fintype G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem faithful_residual {p : G →* Perm I} {q : G →* Perm J}
    (hf : ∀ g h, p g = p h → q g = q h → g = h) :
    Function.Injective (residual p q) := by
  intro g h e
  exact Subtype.ext (hf _ _ ((MonoidHom.mem_ker.mp g.property).trans
    (MonoidHom.mem_ker.mp h.property).symm) e)

def rangeIso {q : G →* Perm J} (hf : Function.Injective q) : G ≃* q.range :=
  MulEquiv.ofBijective q.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), q.rangeRestrict_surjective⟩

theorem range_trace (ρ : Representation ℂ G V) {N : Subgroup (Perm J)}
    (e : G ≃* N) (B : Matrix J J ℂ) :
    (ρ.character 1)⁻¹ * ∑ g, ρ.character g * term B (e g).val =
    immanant (Representation.character (ρ.comp e.symm.toMonoidHom)) B := by
  rw [immanant,Representation.char_one,Representation.char_one]
  apply congrArg ((Module.finrank ℂ V : ℂ)⁻¹ * ·)
  apply Fintype.sum_equiv e.toEquiv
  intro g
  change _ = ρ.character (e.symm (e g)) * term B (e g).val
  rw [MulEquiv.symm_apply_apply]

theorem kernel_upper (ρ : Representation ℂ G V) {p : G →* Perm I} {q : G →* Perm J}
    (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hh : Upper (residual p q).range) {B : Matrix J J ℂ} (hb : B.PosSemidef) :
    (ρ.character 1)⁻¹ * (∑ g, if p g = 1 then ρ.character g * term B (q g) else 0) ≤
      B.permanent := by
  let σ : Representation ℂ p.ker V := ρ.comp p.ker.subtype
  rw [kernel_sum p (fun g => ρ.character g * term B (q g))]
  change (σ.character 1)⁻¹ * ∑ g, σ.character g * term B (residual p q g) ≤ B.permanent
  exact (range_trace σ (rangeIso (faithful_residual hf)) B).trans_le (upper_all hh hb _)

end Reduction
end Lieb
