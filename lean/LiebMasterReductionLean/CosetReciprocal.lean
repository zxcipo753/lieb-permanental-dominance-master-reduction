module

public import LiebMasterReductionLean.CosetTrial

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

/-- Every occupied fiber of the visible permutation map is bounded with
the actual common kernel, independently of the chosen lift. -/
theorem coset_transfer (ρ : Representation ℂ H V) (h : N ≤ H) (hh : Upper N)
    (hn : ∀ n : N, Acts n.val 1) (u : H) (σ : Perm (Fin b)) (hu : Acts u.val σ)
    {C : Joint a b J} (hp : C.PosSemidef)
    (X : Lists d a b) (he : orbitGram C = Xᴴ * X) :
    ‖mass ρ h u C‖ ≤ (∏ i, reciprocal X i (σ i)) * (sideGram C).permanent.re := by
  have hd : 0 ≤ (sideGram C).permanent.re :=
    (Complex.nonneg_iff.mp (permanent_nonneg (show (sideGram C).PosSemidef from hp.submatrix _))).1
  refine product_inf X σ _ hd (fun D => ?_)
  choose B hb h₀ h₁ hx using fun i => reciprocal_trial X i (σ i) (D i).property
  have hh' (i) : metricTrial X i (σ i) (D i)^2 = packetP (B i) 0 * packetP (B i) 1 := by
    rw [metricTrial,← h₀,← h₁]
    exact Real.sq_sqrt (mul_nonneg (packetP_nonneg (hb i) 0) (packetP_nonneg (hb i) 1))
  refine le_of_sq_le_sq ((trial_transfer ρ h hh hn u σ hu hp hb (by rw [he]; exact hx)).trans_eq ?_)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hd)
  rw [mul_pow,← Finset.prod_pow]
  simp_rw [hh',Finset.prod_mul_distrib]
  ring

end Transfer
end Lieb
