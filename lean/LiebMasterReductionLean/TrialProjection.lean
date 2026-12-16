module

public import LiebMasterReductionLean.LaplaceLoss

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace PairCov.Trial
open Real Tilt _root_.Lieb.Affine Fock MeasureTheory PairAxes
open Panels
variable {n : ℕ} (P : Trial n) (S : Spectrum n)

def moved (i : Fin n) := dilate P.t (P.direction S.U.val i)

theorem moved_proj (i : Fin n) (z : Fin n → ℂ) :
    proj (column S i) (P.point z) = proj (P.moved S i) z := by
  change proj (fun k => S.U.val k i) (P.point z) = _
  rw [proj_point,proj_dilate]
  rfl

theorem moved_unit (i : Fin n) : (S.U.valᴴ*S.U.val) i i = 1 := by
  rw [show S.U.valᴴ*S.U.val = 1 from S.U.property.1,Matrix.one_apply_eq]

theorem moved_square (i : Fin n) :
    square (P.moved S i) = 1+(rotate S P.T i i).re := by
  rw [moved,square_dilate (P.unit_dir (moved_unit S) i) P.nn,
    show (rotate S P.T i i).re = eval P.T S.U.val i from rfl,T,eval_mat]

theorem projection_charge (i : Fin n) :
    (rotate S (P.mat (J ∘ P.t)) i i).re ≤ J ((rotate S P.T i i).re) :=
  P.eval_charge (moved_unit S) i

theorem point_continuous : Continuous P.point :=
  P.U.val.mulVecLin.continuous_of_finiteDimensional.comp
    (dilate P.t).continuous_of_finiteDimensional

theorem normalized_cont {X : Axis.Columns n} (hp : 0 < (Xᴴ*X).permanent.re) :
    Continuous (normalized X) := (Cone.scale (inv_nonneg.mpr hp.le) (Cone.atom X)).continuous

theorem normalized_mean_at (X : Axis.Columns n) :
    Mean (fun z => normalized X (P.point z)) (expected (fun z => normalized X (P.point z))) := by
  let Y := plus P.t * P.U.valᴴ * X
  have he (z) : roots X (P.point z) = roots Y z := by
    unfold roots
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [proj_point,proj_dilate]
    have hv : dilate P.t (P.direction X i) = fun k => Y k i := by
      rw [← dilate_eq,direction,mulVec_mulVec]
      rfl
    rw [hv]
  refine ⟨?_,rfl⟩
  simp only [normalized,Pi.smul_apply,smul_eq_mul,he,mul_assoc]
  exact (roots_mean Y).integrable.const_mul _

end PairCov.Trial
end Lieb
