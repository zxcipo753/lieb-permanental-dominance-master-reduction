module

public import LiebMasterReductionLean.LevelVariance

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real Panels
open Nested Route
variable {b : ℕ} {A : Pack 4 b} {L : Matrix (Fin b) (Fin b) ℝ} {S : Finset (Fin b)}
variable {s : Schedule} {G : Net (Fin b)}
def trial (A : Pack 4 b) (u : Fin b → ℝ) (i : Fin b) :=
  ∑ k, (phi (var A u i k) - u i*Panels.J (var A u i k))

theorem restrict_var {u : Fin b → ℝ} (hz : ∀ j ∉ S, u j = 0) (i : ↥S) (k : Fin 4) :
    covarianceIncrement (A.submatrix (subroots S) (subroots S))
      (fun r => u r.1.val) (i,k) = var A u i.val k := by
  rw [var,covarianceIncrement,covarianceIncrement,Fintype.sum_prod_type,Fintype.sum_prod_type]
  let f (j : Fin b) := ∑ l : Fin 4, ‖A (i.val,k) (j,l)‖^2*u j
  have he : ∑ j ∈ S, f j = ∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [f,hz j hj]
  rw [Finset.sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl)] at he
  exact he

theorem subset_trial (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    {u : Fin b → ℝ} (hn : ∀ i, 0 ≤ u i) (hz : ∀ j ∉ S, u j = 0) :
    (∑ i ∈ S, trial A u i) ≤ log (packetValue A S) := by
  have hh := covariance_of_tilt gaussian_tilt _ _ (hp.submatrix (subroots S))
    (fun r => hu (subroots S r)) (fun r => u r.1.val) (fun r => hn _)
  rw [Fintype.sum_prod_type] at hh
  simp only [restrict_var hz] at hh
  rw [Finset.sum_subtype S (p:=fun j => j ∈ S) (fun _ => Iff.rfl),packetValue,mixed_eq]
  exact hh

def ratio (A : Pack 4 b) (L : Matrix (Fin b) (Fin b) ℝ) (S : Finset (Fin b)) :=
  packetValue A S / ∏ i ∈ S, L i i

theorem value_pos (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (S : Finset (Fin b)) :
    0 < packetValue A S :=
  (Finset.prod_pos (fun i _ => lt_of_lt_of_le
    (show 0 < packetQ A i by simp [packetQ,block,hu]) (packet_sandwich hp i).2)).trans_le
      (value_product hp S)

theorem ratio_pos (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (h : Shape A L)
    (S : Finset (Fin b)) : 0 < ratio A L S :=
  div_pos (value_pos hp hu S) (Finset.prod_pos fun i _ => zero_lt_one.trans_le (h.lower i))

end Levels
end Lieb
