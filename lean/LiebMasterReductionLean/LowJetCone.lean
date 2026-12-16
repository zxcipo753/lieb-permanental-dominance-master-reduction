module

public import LiebMasterReductionLean.LowJet

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter MeasureTheory Topology Tilt Fock _root_.Lieb.Affine
open PairCov Marginal
variable {d n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace Jet
variable {v : Fin d → ℂ}

theorem source_val (Y : Matrix (Fin d) K ℂ) (v : Fin d → ℂ) :
    (fun z => (source Y v z).val) = roots Y :=
  funext fun z => (roots_eq Y z).symm

theorem reindex_source {L : Type} [Fintype L] [DecidableEq L]
    (Y : Matrix (Fin d) K ℂ) (e : L ≃ K) (v : Fin d → ℂ) :
    source (Y.submatrix id e) v = source Y v := by
  have hp (z) : poly (Y.submatrix id e) z = poly Y z :=
    e.prod_comp (fun i => proj (fun k => Y k i) z)
  funext z
  have hd := gradient (Y.submatrix id e) v z
  simp_rw [hp] at hd
  rw [source,source,hp,hd.unique (gradient Y v z)]

theorem pair_source {L : Type} [Fintype L] [DecidableEq L]
    (Y : Matrix (Fin d) K ℂ) (Z : Matrix (Fin d) L ℂ) (v z : Fin d → ℂ) :
    (source Y v z).pair (source Z v z) = source (Y.fromCols Z) v z := by
  have hp (w) : poly (Y.fromCols Z) w = poly Y w * poly Z w := by
    rw [poly,Fintype.prod_sum_type];rfl
  have hd := gradient (Y.fromCols Z) v z
  simp_rw [hp] at hd
  have he := hd.unique ((gradient Y v z).fun_mul (gradient Z v z))
  rw [source,source,source,hp,he,zero_smul,add_zero,simple_pair]

abbrev Field (d : ℕ) := (Fin d → ℂ) → Jet

inductive From (v : Fin d → ℂ) : Field d → Prop
  | atom {n : ℕ} (Y : Matrix (Fin d) (Fin n) ℂ) : From v (source Y v)
  | add {f g} : From v f → From v g → From v (fun z => (f z).plus (g z))
  | scale {f} {t : ℝ} : 0 ≤ t → From v f → From v (fun z => (f z).times t)

namespace From
variable {f g : Field d}

theorem of_matrix (Y : Matrix (Fin d) K ℂ) : From v (source Y v) := by
  rw [← reindex_source Y (Fintype.equivFin K).symm]
  exact atom _

theorem times_atom (hf : From v f) (Y : Matrix (Fin d) (Fin n) ℂ) :
    From v (fun z => (f z).pair (source Y v z)) := by
  induction hf with
  | atom Z => simp_rw [pair_source];exact of_matrix _
  | add _ _ hi hj => simp_rw [plus_pair];exact add hi hj
  | scale hc _ ih => simp_rw [times_pair];exact scale hc ih

theorem product (hf : From v f) (hg : From v g) :
    From v (fun z => (f z).pair (g z)) := by
  induction hg with
  | atom Z => exact hf.times_atom Z
  | add _ _ hi hj =>
    have he (a b c : Jet) : a.pair (b.plus c) = (a.pair b).plus (a.pair c) := by
      rw [pair_comm,plus_pair,pair_comm a,pair_comm a]
    simp_rw [he]
    exact add hi hj
  | scale hc _ ih =>
    have he (a b : Jet) (t : ℝ) : a.pair (b.times t) = (a.pair b).times t := by
      rw [pair_comm,times_pair,pair_comm a]
    simp_rw [he]
    exact scale hc ih

theorem cone (hf : From v f) : Cone d (fun z => (f z).val) := by
  induction hf with
  | atom Y => rw [source_val]; exact Cone.atom _
  | add _ _ hi hj => exact hi.add hj
  | scale hc _ ih => exact Cone.scale hc ih
end From

end Jet

end Low
end Lieb
