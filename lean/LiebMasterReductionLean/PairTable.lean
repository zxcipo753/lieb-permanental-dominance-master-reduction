module

public import LiebMasterReductionLean.OppositeFace
public import LiebMasterReductionLean.PairGain

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Discount
open Real Nested Route

variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ}

/-- Sufficient matrix data for the Gaussian comparison with fourth-root scaling. -/
structure Data (A : Pack 4 b) (L : Matrix (Fin b) (Fin b) ℝ) : Prop where
  lower : ∀ i, 1 ≤ L i i
  upper : ∀ i, L i i ≤ 8
  nn : ∀ i j, 0 ≤ L i j
  cap : ∀ i j, i ≠ j → L i j ^ 2 ≤ L i i * L j j
  row : ∀ i j, L i j ^ 2 ≤ ∏ k, rowEnergy (block A i j) k

def table (A : Pack 4 b) := replaceDiag (prices A pairAbs) (fun i => Pairs.envelope (block A i i))

theorem diag (A : Pack 4 b) (i : Fin b) : table A i i = Pairs.envelope (block A i i) :=
  ite_eq_left rfl

theorem off (A : Pack 4 b) {i j : Fin b} (hij : i ≠ j) :
    table A i j = pairAbs (block A i j) := ite_eq_right hij

theorem symm (hp : A.PosSemidef) : (table A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [off _ (Ne.symm h),off _ h,block_adjoint hp i j,Pairs.price_adjoint]

theorem table_le (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (i : Fin b) :
    table A i i ≤ packetP A i := by
  rw [diag]
  exact Pairs.envelope_le (block_psd hp i) (fun r => hu (i,r))

theorem bigger (A : Pack 4 b) : (prices A pairAbs).permanent ≤ (table A).permanent := by
  apply perm_mono (fun _ _ => Pairs.nonnegative _)
  intro i j
  by_cases h : i = j
  · subst j
    rw [diag]
    exact Pairs.envelope_ge _
  exact (off A h).ge

theorem envelope_bound {G : Square 4} (hp : G.PosSemidef) (hu : ∀ r, G r r = 1) :
    Pairs.envelope G ≤ 8 := by
  have hb : (paired G).PosSemidef := hp.submatrix _
  have he (i j : Fin 2) : Pairs.half G i j ≤ 2 := by
    have ht (r s : Fin 2) : ‖block (paired G) i j r s‖ ^ 2 ≤ 1 := by
      have hh := psd_edge hb (i,r) (j,s)
      have hn (k) : paired G k k = 1 := hu _
      rw [hn,hn,Complex.one_re,one_mul] at hh
      exact hh
    rw [Pairs.half,Pairs.energy]
    simp only [Fin.sum_univ_two]
    linarith only [ht 0 0,ht 0 1,ht 1 0,ht 1 1]
  rw [Pairs.envelope_value hp]
  linarith only [mul_le_mul (he 0 0) (he 1 1) (Pairs.half_nonneg _ _ _) (by norm_num),
    pow_le_pow_left₀ (Pairs.half_nonneg _ _ _) (he 0 1) 2]

theorem table_data (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) : Data A (table A) := by
  have hd (i) := Pairs.envelope_one (block_psd hp i) (fun r => hu (i,r))
  constructor
  · exact fun i => (hd i).trans_eq (diag A i).symm
  · exact fun i => (diag A i).trans_le (envelope_bound (block_psd hp i) (fun r => hu (i,r)))
  · exact fun i j => ite_nonneg (zero_le_one.trans (hd i)) (Pairs.nonnegative _)
  · intro i j h
    rw [diag,diag,off _ h]
    exact Pairs.envelope_cross hp i j
  · intro i j
    by_cases h : i = j
    · subst j
      rw [diag]
      exact Pairs.envelope_rows (block_psd hp i) (fun r => hu (i,r))
    rw [off _ h]
    exact Pairs.row_squared _

end Discount
end Lieb
