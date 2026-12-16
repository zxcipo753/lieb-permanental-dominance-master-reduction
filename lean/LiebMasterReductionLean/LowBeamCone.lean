module

public import LiebMasterReductionLean.LowBeam

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
variable {d : ℕ} {H X : Weight d}
open PairCov Marginal
variable {M N : Square d} {b : ℝ} {v z : Fin d → ℂ}

theorem beam_from (hp : M.PosSemidef) (hb : 0 ≤ b) (v) :
    Jet.From v (beam b M v) := by
  obtain ⟨P,rfl⟩ := Trial.of_psd hp
  rw [Trial.T,mat_as_sum]
  suffices ∀ s : Finset (Fin d), Jet.From v (beam b (∑ i ∈ s,
      (P.t i : ℂ) • axis (vector P i)) v) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact beam_null hb _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he (A B : Square d) : beam b (A+B) v =
        fun z => (beam 0 A v z).plus (beam b B v z) := by
      funext z
      simpa only [zero_add] using beam_add A B 0 b v z
    rw [he]
    simp_rw [beam_scale]
    exact ((beam_axis _ _).scale (P.nn i)).add ih

theorem price_axis_nonneg (v) (hh : Cone d H) : 0 ≤ price (axis v) H := by
  obtain ⟨f,hf,rfl⟩ := Jet.realize v hh
  exact (Mean.const 0).le hf.mean fun z => (hf.valid z).2.1

theorem price_add (hp : M.PosSemidef) (hq : N.PosSemidef) (hh : Cone d H) :
    price (M+N) H = price M H + price N H := by
  have he : ker (M+N) * H = ker M * H + ker N * H := by
    funext z
    simp only [Pi.mul_apply,Pi.add_apply,ker,quad,add_mulVec,dotProduct_add,trace_add,Complex.add_re]
    ring
  rw [price,he]
  exact ((kernel_mean hp hh).add (kernel_mean hq hh)).value

theorem price_scale (hp : M.PosSemidef) (hh : Cone d H) (t : ℝ) :
    price ((t : ℂ) • M) H = t * price M H := by
  have he : ker ((t:ℂ) • M)*H = t • (ker M * H) := by
    funext z
    simp only [Pi.mul_apply,Pi.smul_apply,ker,quad,smul_mulVec,dotProduct_smul,trace_smul,
      smul_eq_mul,Complex.re_ofReal_mul]
    ring
  rw [price,he]
  exact ((kernel_mean hp hh).mul _).value

theorem price_sum (P : Trial d) (hh : Cone d H) :
    price P.T H = ∑ i, P.t i * price (axis (vector P i)) H := by
  rw [Trial.T,mat_as_sum]
  suffices ∀ s : Finset (Fin d), price (∑ i ∈ s, (P.t i : ℂ) • axis (vector P i)) H =
      ∑ i ∈ s, P.t i * price (axis (vector P i)) H from this _
  intro s
  have hp (i) : ((P.t i : ℂ) • axis (vector P i)).PosSemidef :=
    (axis_psd _).smul (cast_mono (P.nn i))
  induction s using Finset.induction_on with
  | empty => simp [price,ker,quad,expected]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      price_add (hp i) (posSemidef_sum _ (fun j _ => hp j)) hh,
      ih,price_scale (axis_psd _) hh]

end Low
end Lieb
