module

public import LiebMasterReductionLean.ClockCell

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
/-- A rectangular subdivision. A negative right endpoint designates
an unbounded signal interval. All finite split points are checked. -/
inductive Tile
  | box (v : Witness) (i j u w : ℤ)
  | ray (v : Witness) (i j : ℤ)
  | cutX (r : ℤ) (left right : Tile)
  | cutQ (r : ℤ) (left right : Tile)

namespace Tile

def check (p : Panel) : Tile → ℤ → ℤ → ℤ → ℤ → Bool
  | .box v i j u w, a, b, c, d =>
    decide (0 ≤ c) && decide (0 ≤ d) && decide (d ≤ 28*unit) && v.cell p a b c d i j u w
  | .ray v i j, a, b, c, _ =>
    decide (28*unit ≤ c) && v.tail p a b i j
  | .cutX r u v, a, b, c, d =>
    check p u a r c d && check p v r b c d
  | .cutQ r u v, a, b, c, d =>
    decide (0 ≤ r) && check p u a b c r && check p v a b r d

variable {p : Panel} {a b c d : ℤ} {x q : ℝ}

theorem complete (t : Tile) (hk : 0.75 ≤ val p.coeff) (h : t.check p a b c d = true)
    (ha : val a ≤ x) (hb : x ≤ val b) (hc : val c ≤ q) (hd : q ≤ val d ∨ d < 0) :
    p.Under x q := by
  have hz : val (28*unit) = 28 := by norm_num [val,unit]
  induction t generalizing a b c d with
  | box v i j u w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl,hr⟩,hh⟩,hv⟩ := h
    exact Witness.cell_ok hv (by linarith) (val_nonneg.mpr hl) ((val_le.mpr hh).trans_eq hz)
      ha hb hc (hd.resolve_right hr.not_gt)
  | ray v i j =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Witness.tail_ok h.2 hk ha hb (hz.ge.trans ((val_le.mpr h.1).trans hc))
  | cutX r u v hu hv =>
    simp only [check,Bool.and_eq_true] at h
    rcases le_total x (val r) with hh|hh
    · exact hu h.1 ha hh hc hd
    exact hv h.2 hh hb hc hd
  | cutQ r u v hu hv =>
    simp only [check,Bool.and_eq_true] at h
    rcases le_total q (val r) with hh|hh
    · exact hu h.1.2 ha hb hc (.inl hh)
    exact hv h.2 ha hb hh hd

def passes (p : Panel) (t : Tile) :=
  p.valid && decide (750000000000 ≤ p.coeff) && t.check p 782500000000 unit 0 (-1)

end Tile

def Panel.Proved (p : Panel) := p.valid = true ∧ ∀ x, validShape x → ∀ q, 0 ≤ q → p.Under x q

theorem Tile.proved {p : Panel} {t : Tile} (h : t.passes p = true) : p.Proved := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun x hx q hq => complete t ?_ h.2 ?_ ?_ ?_ (Or.inr (by norm_num))⟩
  · exact (show val 750000000000 = 0.75 by norm_num [val,unit]).ge.trans (val_le.mpr h.1.2)
  · exact (show val 782500000000 = 0.7825 by norm_num [val,unit]).le.trans hx.1
  · simpa using hx.2
  simpa using hq

end Clock
end Lieb
