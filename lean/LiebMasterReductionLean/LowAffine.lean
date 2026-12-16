module

public import LiebMasterReductionLean.LowMajorant

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal

variable {b : ℝ} {M : Square d}

theorem real_trace (P : Trial d) : P.T.trace.re = ∑ i, P.t i := by
  rw [Trial.T,Trial.mat,trace_mul_comm,← Matrix.mul_assoc,
    show P.U.valᴴ*P.U.val = 1 from P.U.property.1,Matrix.one_mul]
  simp [diagReal,trace]

theorem affine_cone (hb : 0 ≤ b) (hp : M.PosSemidef) :
    Cone d (affine b M) := by
  obtain ⟨P,rfl⟩ := Trial.of_psd hp
  have hh : Cone d (affine b (diagReal P.t)) := by
    let G := fun i => P.t i • (fun z : Fin d → ℂ => ‖z i‖^2)
    have h (i) : Cone d (G i) := by
      have he : (fun z : Fin d → ℂ => ‖z i‖^2) = (fun z => ‖proj (Pi.single i 1) z‖^2) := by
        ext z; simp [proj]
      exact Cone.scale (P.nn i) (he ▸ Cone.linear _)
    have he : affine b (diagReal P.t) = (fun _ => b) + ∑ i, G i := by
      ext z; simp [affine,diag_quad,Finset.sum_apply,G]
    rw [he]
    exact (Cone.constant hb).add (Cone.sum _ _ fun i _ => h i)
  have he : affine b P.T = pull P.U.valᴴ (affine b (diagReal P.t)) := by
    ext z; rw [pull,affine,affine,adjoint_form,conjTranspose_conjTranspose];rfl
  rw [he]
  exact pull_cone _ hh

theorem tilted_compare (P : Trial d) (h : Cone d H) (hb : 0 ≤ b)
    (he : b+P.T.trace.re = 3/4) (hu : ∀ i, P.t i ≤ 1/4) :
    Compare H (affine b P.T) := by
  rw [real_trace] at he
  intro s hs
  have hG := pull_cone P.U.val h
  obtain ⟨m,hm,hl⟩ := diagonal_compare hG P.nn hu hb he s hs
  have hp : P.U.valᴴ*P.U.val = 1 := P.U.property.1
  have hq : P.U.val*P.U.valᴴ = 1 := P.U.property.2
  have hv : expected (pull P.U.val H) = expected H :=
    (rotation h.mean h.continuous P.U.val hp).value
  rw [hv] at hl
  refine ⟨m,?_,hl⟩
  have hd : (diagReal P.t).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => by simpa using P.nn i)
  have hc := (affine_cone hb hd).continuous
  have hr := PairCov.rotation hm (hG.continuous.mul
    (Real.continuous_exp.comp (hc.mul (continuous_const (y:=s))).neg)) P.U.valᴴ
    (by rw [conjTranspose_conjTranspose]; exact hq)
  refine hr.change (fun z => ?_) rfl
  simp only [pull,mulVec_mulVec,hq,one_mulVec,affine,adjoint_form,conjTranspose_conjTranspose]
  rfl

end Low
end Lieb
