module

public import LiebMasterReductionLean.LightPrices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace SparseRow
open Real Route Discount
variable {b : ℕ} {M : Matrix (Fin b) (Fin b) ℝ}

variable {A : Pack 4 b}

theorem light_delete {B : Pack 4 (b+1)} (hp : B.PosSemidef) (hu : ∀ r, B r r = 1)
    (hl : Light (edges (table B))) (i : Fin (b+1)) :
    Light (edges (table (deletePacket B i))) := by
  rw [← table_face,face_edges]
  exact face_light (edges_nn (table_data hp hu).nn) hl i

theorem small_rows (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hl : Light (edges (table A))) : (table A).permanent ≤ A.permanent.re := by
  induction b using Nat.twoStepInduction with
  | zero => simp [permanent_isEmpty]
  | one =>
    rw [permanent_eq_elem_of_subsingleton _ 0]
    have he := table_le hp hu 0
    rw [← value_single,show ({0} : Finset (Fin 1)) = Finset.univ by decide,value_univ] at he
    exact he
  | more b ih _ =>
    obtain ⟨i,j,h⟩ := largest (edges_diag (table A))
    have he := drop_two (table_data hp hu) hl i j (sqrt_nonneg _) h
    rw [table_face,table_face] at he
    have hb := delete_psd hp i
    have hk := delete_psd hb j
    have hy := ih hk (fun _ => hu _) (light_delete hb (fun _ => hu _) (light_delete hp hu hl i) j)
    have hx := paid hp hu (Fin.succAbove_ne i j).symm
    have ht : 0 ≤ (table (deletePacket (deletePacket A i) j)).permanent := by
      rw [perm_rows]
      exact Finset.sum_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => (table_data hk (fun _ => hu _)).nn _ _
    exact he.trans ((mul_le_mul hx hy ht (value_nonneg hp _)).trans (double_cut hp i j))

theorem unsigned (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (hl : Light (edges (table A))) : quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  exact ⟨h₁,h₂,h₃,(cast_mono ((bigger _).trans (small_rows hp hu hl))).trans
    (real_cast (permanent_nonneg hp)).le⟩

end SparseRow
end Lieb
