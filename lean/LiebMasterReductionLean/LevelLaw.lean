module

public import LiebMasterReductionLean.LevelNetwork

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
namespace Net
variable {ι : Type} [Fintype ι] (G : Net ι) {i j k : ι}
def v := weight ∘ G.level
def r (i : ι) := (G.N *ᵥ G.v) i / G.v i
def p (i j : ι) := G.N i j * G.v j / (G.r i * G.v i)

theorem v_pos (i : ι) : 0 < G.v i := weight_pos _
theorem v_one (hi : G.level i = 0) : G.v i = 1 := weight_one.mpr hi
theorem r_eq (i : ι) : G.r i * G.v i = (G.N *ᵥ G.v) i := div_mul_cancel₀ _ (G.v_pos i).ne'
theorem r_floor (i : ι) : 0.7 * 0.988 ≤ G.r i := by
  refine le_div_iff₀ (G.v_pos i) |>.mpr (le_trans ?_ (G.lo i))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rho_floor (by norm_num)) (G.v_pos i).le
theorem r_sqrt (i : ι) : 0.831^2 ≤ G.r i := by linarith only [G.r_floor i]
theorem r_pos (i : ι) : 0 < G.r i := by linarith only [G.r_floor i]
theorem r_cap (hi : G.level i ≠ 0) : G.r i ≤ 0.7 := (div_le_iff₀ (G.v_pos i)).mpr (G.hi i hi)
theorem p_nonneg (i j : ι) : 0 ≤ G.p i j :=
  div_nonneg (mul_nonneg (G.nn _ _) (G.v_pos _).le)
    (mul_nonneg (G.r_pos _).le (G.v_pos _).le)
theorem p_eq (i j : ι) : G.p i j * (G.r i * G.v i) = G.N i j * G.v j :=
  div_mul_cancel₀ _ (mul_pos (G.r_pos _) (G.v_pos _)).ne'
theorem p_zero (i j : ι) : G.p i j = 0 ↔ G.N i j = 0 := by
  simp [p,(G.v_pos _).ne',(G.r_pos _).ne']
theorem p_diag (i : ι) : G.p i i = 0 := (G.p_zero _ _).mpr (G.diag i)
theorem p_sum (i : ι) : ∑ j, G.p i j = 1 := by
  simp only [p,← Finset.sum_div]
  apply (div_eq_one_iff_eq (mul_pos (G.r_pos i) (G.v_pos i)).ne').mpr
  rw [r_eq]; rfl
theorem p_le (i j : ι) : G.p i j ≤ 1 :=
  (Finset.single_le_sum (f:=G.p i) (fun k _ => G.p_nonneg i k)
    (Finset.mem_univ j)).trans_eq (G.p_sum i)

def share (i : ι) (S : Finset ι) := ∑ j ∈ S, G.p i j
theorem share_nn (i : ι) (S : Finset ι) : 0 ≤ G.share i S :=
  Finset.sum_nonneg fun j _ => G.p_nonneg i j
theorem share_le (i : ι) (S : Finset ι) : G.share i S ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun j _ _ => G.p_nonneg i j)).trans_eq (G.p_sum i)
theorem share_eq (i : ι) (S : Finset ι) :
    G.share i S * (G.r i * G.v i) = ∑ j ∈ S, G.N i j * G.v j := by
  rw [share,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => G.p_eq i j
theorem share_compl [DecidableEq ι] (i : ι) (S : Finset ι) :
    G.share i Sᶜ = 1-G.share i S := by
  rw [eq_sub_iff_add_eq,add_comm,share,share,Finset.sum_add_sum_compl,p_sum]

end Net

end Levels
end Lieb
