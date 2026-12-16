module

public import LiebMasterReductionLean.EdgeFrame

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace TwoEnds
open Real Route Discount SparseRow
variable {a b k : ℕ} {A : Pack a b} {M : Matrix (Fin b) (Fin b) ℝ}

/-- Finite positive-edge deletion condition of Section 6. The two omitted
indices are i and i.succAbove j in the original matrix. -/
def Critical (M : Matrix (Fin (b+2)) (Fin (b+2)) ℝ) : Prop :=
  ∀ i j, 0 < M i (i.succAbove j) →
    (1+2*M i (i.succAbove j)) * (1+face (face M i) j).permanent < (1+M).permanent

structure Scales (M : Matrix (Fin b) (Fin b) ℝ) (x u : Fin b → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  positive : ∀ i, 0 < u i
  fixed : Balance.update 0 M x = x
  balanced : ∀ i, Balance.radius (x i) = ∑ j, M i j * (u j/u i)
  coeff : ∀ i j, 0 < M i j → u i = Balance.coefficient (x i)

/-- The remaining entropy comparison, expressed entirely over real matrices. -/
def EdgeEntropy : Prop :=
  ∀ b (M : Matrix (Fin (b+2)) (Fin (b+2)) ℝ), M.IsSymm → (∀ i, M i i = 0) →
    (∀ i j, 0 ≤ M i j) → (∀ i j, M i j ≤ 1) → Critical M →
    ∀ x u, Scales M x u → log (1+M).permanent ≤ ∑ i, gain (x i)

theorem Framed.scales (h : Framed A M k) : ∃ x u, Scales M x u := by
  obtain ⟨x,u,hx,hu,hf,hr,he⟩ := Balance.scales_exist (B:=0) (fun _ => le_rfl) h.nn h.symm
  simp only [Pi.zero_apply,zero_add] at hr
  exact ⟨x,u,hx,hu,hf,hr,he⟩

theorem of_entropy (hc : EdgeEntropy) (h : Framed A M k) :
    (1+M).permanent ≤ A.permanent.re^k := by
  induction b using Nat.twoStepInduction with
  | zero => simp [permanent_isEmpty]
  | one => exact small h.toBudget (fun i => by
      simp [Route.radius,Subsingleton.elim (0:Fin 1) i,h.diag])
  | more b ih _ =>
    by_contra! hf
    have he : Critical M := by
      intro i j _
      exact (h.toBudget.cover i j (ih ((h.delete i).delete j))).trans_lt hf
    have hp := pow_pos (Balance.unit_positive h.psd h.roots) k
    obtain ⟨x,u,hs⟩ := h.scales
    exact (Real.log_lt_log hp hf).not_ge
      ((hc b M h.symm h.diag h.nn h.cap he x u hs).trans (h.lower hs.nonneg hs.fixed))

end TwoEnds
end Lieb
