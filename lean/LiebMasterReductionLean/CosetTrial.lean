module

public import LiebMasterReductionLean.MetricInfimum

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
open Reduction
variable {a b d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  {H N : Subgroup (Perm (Letters a b J))}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def Acts (g : Perm (Letters a b J)) (σ : Perm (Fin b)) : Prop :=
  ∃ (τ : Word a b) (o : Perm J), g = Equiv.sumCongr (Equiv.prodShear σ τ) o

def mass (ρ : Representation ℂ H V) (h : N ≤ H) (u : H) (C : Joint a b J) :=
  (ρ.character 1)⁻¹ * ∑ n : N,
    ρ.character (u * Subgroup.inclusion h n) * term C (u.val * n.val)

theorem trial_transfer (ρ : Representation ℂ H V) (h : N ≤ H) (hh : Upper N)
    (hn : ∀ n : N, Acts n.val 1) (u : H) (σ : Perm (Fin b)) (hu : Acts u.val σ)
    {C : Joint a b J} (hp : C.PosSemidef)
    {B : Fin b → Pack a 2} (hb : ∀ i, (B i).PosSemidef)
    (hx : ∀ i, block (B i) 0 1 = block (orbitGram C) i (σ i)) :
    ‖mass ρ h u C‖^2 ≤ ((∏ i, packetP (B i) 0) * (sideGram C).permanent.re) *
      ((∏ i, packetP (B i) 1) * (sideGram C).permanent.re) := by
  obtain ⟨τ,o,he⟩ := hu
  have hd : (sideGram C).PosSemidef := hp.submatrix _
  have hs := coset_squared ρ (Subgroup.inclusion h) hh
    (direct_psd (separate_positive hb) hd) (path 0 1 1) (path 1 τ o) 1 u
  have hm : cosetEntry ρ (Subgroup.inclusion h) 1 u
      ((trialGram B (sideGram C)).submatrix (path 0 1 1) (path 1 τ o)) = mass ρ h u C := by
    unfold cosetEntry mass
    simp only [inv_one,mul_one]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ => ?_)
    obtain ⟨κ,l,hk⟩ := hn n
    rw [he,hk,path_term _ _ _ _ _ _ _ hx]
  rw [← hm,← path_perm hb hd 0 1 1,← path_perm hb hd 1 τ o]
  exact hs

end Transfer
end Lieb
