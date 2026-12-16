module

public import LiebMasterReductionLean.PairMatching

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Pairs

def regroup : Fin 4 × Fin 2 ≃ Fin 2 × Fin 4 :=
  ((pairing.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.refl _).prodCongr pairing)

def grid (A : Pack 4 2) : Pack 2 4 := A.submatrix regroup regroup

def w (B : Pack 2 4) (i j : Fin 4) := weight (block B i j)

theorem w_symm {B : Pack 2 4} (hp : B.PosSemidef) (i j : Fin 4) :
    w B j i = w B i j := by rw [w,w,block_adjoint hp i j,weight_adj]

theorem w_diag {B : Pack 2 4} (hp : B.PosSemidef) (i : Fin 4) :
    w B i i = packetP B i := weight_diag (block_psd hp i)

theorem grid_expansion {A : Pack 4 2} (hp : A.PosSemidef) :
    let B := grid A
    (prices A pairAbs).permanent =
    (packetP B 0 * packetP B 1 + w B 0 1 ^2) * (packetP B 2 * packetP B 3 + w B 2 3 ^2) +
    (w B 0 2 * w B 1 3 + w B 0 3 * w B 1 2)^2 := by
  intro B
  have hb : B.PosSemidef := hp.submatrix _
  rw [perm_two]
  have h (M : Square 4) : pairAbs M = weight (block (paired M) 0 0) * weight (block (paired M) 1 1) +
      weight (block (paired M) 0 1) * weight (block (paired M) 1 0) := by
    rw [pair_unsigned,perm_two]
    rfl
  simp only [prices,of_apply,h]
  change (w B 0 0*w B 1 1 + w B 0 1*w B 1 0) * (w B 2 2*w B 3 3 + w B 2 3*w B 3 2) +
    (w B 0 2*w B 1 3+w B 0 3*w B 1 2)*(w B 2 0*w B 3 1+w B 2 1*w B 3 0) = _
  rw [w_diag hb,w_diag hb,w_diag hb,w_diag hb,w_symm hb 0 1,w_symm hb 2 3,
    w_symm hb 0 2,w_symm hb 1 3,w_symm hb 1 2,w_symm hb 0 3]
  ring

theorem grid_bound {B : Pack 2 4} (hp : B.PosSemidef) :
    (packetP B 0 * packetP B 1 + w B 0 1 ^2) * (packetP B 2 * packetP B 3 + w B 2 3 ^2) +
    (w B 0 2 * w B 1 3 + w B 0 3 * w B 1 2)^2 ≤ B.permanent.re := by
  have h₁ := matching hp 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h₂ := (matching_floor hp 0 2 1 3).trans
    (matching hp 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
  have h₃ := (matching_floor hp 0 3 1 2).trans
    (matching hp 0 3 1 2 (by decide) (by decide) (by decide) (by decide))
  have ht := sq_nonneg (w B 0 2 * w B 1 3 - w B 0 3 * w B 1 2)
  have hx := sq_nonneg (w B 0 1 * w B 2 3)
  unfold w at ht hx ⊢
  unfold mass at h₁
  linarith only [h₁,h₂,h₃,ht,hx]

end Pairs

/-- The unsigned comparison on two packets retains all eight monomials
in each of the four prices. -/
theorem pair_two {A : Pack 4 2} (hp : A.PosSemidef) :
    quarticChain A (prices A pairSum) (prices A pairAbs) := by
  obtain ⟨h₁,h₂,h₃⟩ := pair_comparisons hp
  refine ⟨h₁,h₂,h₃,?_⟩
  have he := Pairs.grid_bound (show (Pairs.grid A).PosSemidef from hp.submatrix _)
  rw [← Pairs.grid_expansion hp,Pairs.grid,perm_reindex] at he
  exact (cast_mono he).trans (real_cast (permanent_nonneg hp)).le

end Lieb
