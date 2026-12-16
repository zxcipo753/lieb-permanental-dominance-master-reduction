module

public import LiebMasterReductionLean.BlockCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b d : ℕ}

theorem packet_gram (X : Lists d a b) (i j : Fin b) :
    block (Xᴴ * X) i j = (packet X i)ᴴ * packet X j := by
  rw [block, submatrix_mul _ _ _ id _ Function.bijective_id, packet, packet,
    conjTranspose_submatrix]

theorem packet_metric (X : Lists d a b) (D : Square d) (i j : Fin b) :
    block (Xᴴ * D * X) i j = (packet X i)ᴴ * D * packet X j := by
  rw [block, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id, packet, packet,
    conjTranspose_submatrix, submatrix_id_id]

theorem reciprocal_trial (X : Lists d a b) (i j : Fin b) {D : Square d} (hD : D.PosDef) :
    ∃ B : Pack a 2, B.PosSemidef ∧
      block B 0 0 = (packet X i)ᴴ * D * packet X i ∧
      block B 1 1 = (packet X j)ᴴ * D⁻¹ * packet X j ∧
      block B 0 1 = block (Xᴴ * X) i j := by
  let Y := D⁻¹ * packet X j
  let Z : Lists d a 2 := Matrix.of fun k q => if q.1 = 0 then packet X i k q.2 else Y k q.2
  have h0 : packet Z 0 = packet X i := by ext; simp [packet, Z]
  have h1 : packet Z 1 = Y := by ext; simp [packet, Z]
  have hY : D * Y = packet X j := by
    rw [show Y = D⁻¹ * packet X j from rfl, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hD.isUnit.map Matrix.detMonoidHom), Matrix.one_mul]
  refine ⟨Zᴴ * D * Z, hD.posSemidef.conjTranspose_mul_mul_same _, ?_, ?_, ?_⟩
  · rw [packet_metric, h0]
  · rw [packet_metric, h1, Matrix.mul_assoc, hY, show Y = D⁻¹ * packet X j from rfl,
      Matrix.conjTranspose_mul, hD.inv.isHermitian.eq]
  · rw [packet_metric, h0, h1, Matrix.mul_assoc, hY, packet_gram]

def metricTrial (X : Lists d a b) (i j : Fin b) (D : {M : Square d // M.PosDef}) : ℝ :=
  Real.sqrt (((packet X i)ᴴ * D.val * packet X i).permanent.re *
     ((packet X j)ᴴ * D.val⁻¹ * packet X j).permanent.re)

theorem reciprocal_le_trial (X : Lists d a b) (i j : Fin b) (D : {M : Square d // M.PosDef}) :
    reciprocal X i j ≤ metricTrial X i j D := by
  refine ciInf_le (f := metricTrial X i j) ⟨0, ?_⟩ D
  rintro _ ⟨M,rfl⟩
  exact Real.sqrt_nonneg _

theorem le_reciprocal (X : Lists d a b) (i j : Fin b) {t : ℝ}
    (h : ∀ D, t ≤ metricTrial X i j D) : t ≤ reciprocal X i j := by
  have : Nonempty {M : Square d // M.PosDef} := ⟨⟨1, PosDef.one⟩⟩
  exact le_ciInf h

theorem reciprocal_symm (X : Lists d a b) (i j : Fin b) :
    reciprocal X i j = reciprocal X j i := by
  suffices h : ∀ u v, reciprocal X u v ≤ reciprocal X v u from (h i j).antisymm (h j i)
  intro u v
  refine le_reciprocal X v u fun ⟨D, hD⟩ => ?_
  have := hD.isUnit.invertible
  have he := reciprocal_le_trial X u v ⟨D⁻¹, hD.inv⟩
  simp only [metricTrial, Matrix.inv_inv_of_invertible] at he ⊢
  rwa [mul_comm] at he

theorem reciprocal_upper (X : Lists d a b) (i j : Fin b) :
    reciprocal X i j ≤ Real.sqrt (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) := by
  have h := reciprocal_le_trial X i j ⟨1, PosDef.one⟩
  simpa [packetP, packet_gram, metricTrial] using h

theorem price_reciprocal (X : Lists d a b) (i j : Fin b) (F : Square a → ℝ)
    (h : ∀ B : Pack a 2, B.PosSemidef →
      F (block B 0 1) ^ 2 ≤ packetP B 0 * packetP B 1) :
    F (block (Xᴴ * X) i j) ≤ reciprocal X i j := by
  refine le_reciprocal X i j fun ⟨D, hD⟩ => Real.le_sqrt_of_sq_le ?_
  obtain ⟨B,hB,h0,h1,h01⟩ := reciprocal_trial X i j hD
  have he := h B hB
  rwa [packetP, packetP, h0, h1, h01] at he

theorem pd_reciprocal (X : Lists d a b) (i j : Fin b) :
    maxPD (block (Xᴴ * X) i j) ≤ reciprocal X i j :=
  price_reciprocal X i j maxPD fun _ h => pd_edge h _ _

theorem reciprocal_diag (X : Lists d a b) (i : Fin b) :
    reciprocal X i i = packetP (Xᴴ * X) i := by
  have h := posSemidef_conjTranspose_mul_self X
  refine le_antisymm ?_ ((pd_diag h i).ge.trans (pd_reciprocal X i i))
  have e := reciprocal_upper X i i
  rwa [← sq, Real.sqrt_sq (packetP_nonneg h i)] at e

end Lieb
