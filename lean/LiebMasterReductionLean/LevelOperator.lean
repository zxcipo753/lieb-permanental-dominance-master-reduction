module

public import LiebMasterReductionLean.LevelWitness

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ}

theorem subeigenvalue {v : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) (hi : ∃ i, 0 < v i)
    (hv : ∀ i, 0 ≤ v i) (h : ∀ i, r*v i ≤ (M *ᵥ v) i) : r ≤ ‖M‖ := by
  have hp : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr (by
    intro he
    obtain ⟨i,hi⟩ := hi
    exact hi.ne' (congrArg (fun x : EuclideanSpace ℝ ι => x.ofLp i) he))
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (M.l2_opNorm_mulVec v)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Real.norm_eq_abs,sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hr (hv i)) (h i) 2

theorem op_mono (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j) (he : ∀ i j, N i j ≤ M i j) :
    ‖N‖ ≤ ‖M‖ := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨v,hi,hv,hu⟩ := seed hs hn ((norm_nonneg M).trans hr.le) hr'
  refine hr.not_ge (subeigenvalue ((norm_nonneg M).trans hr.le) hi (fun i => (hv i).1) ?_)
  intro i
  exact (hu i).trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (he i j) (hv j).1)

variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

theorem normalized_sym (A : Pack 4 b) (hs : L.IsSymm) : (normalizedEdges A L).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [normalizedEdges,of_apply,hs.apply i j,mul_comm (packetP A j),eq_comm (a:=j) (b:=i)]

theorem normalized_nn (A : Pack 4 b) (hn : ∀ i j, 0 ≤ L i j) (i j : Fin b) :
    0 ≤ normalizedEdges A L i j :=
  ite_nonneg le_rfl (div_nonneg (hn i j) (Real.sqrt_nonneg _))

theorem norm_le_edges (h : Nested.Shape A L) (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hp : ∀ i, L i i ≤ packetP A i) :
    ‖normalizedEdges A L‖ ≤ ‖Route.edges L‖ := by
  apply op_mono (normalized_sym A hs) (normalized_nn A hn)
  intro i j
  rw [normalizedEdges,Route.edges,of_apply,of_apply]
  split
  · exact le_rfl
  exact div_le_div_of_nonneg_left (hn i j) (Real.sqrt_pos.mpr
    (mul_pos (zero_lt_one.trans_le (h.lower i)) (zero_lt_one.trans_le (h.lower j))))
    (Real.sqrt_le_sqrt (mul_le_mul (hp _) (hp _) (hn _ _) ((hn _ _).trans (hp _))))

end Levels
end Lieb
