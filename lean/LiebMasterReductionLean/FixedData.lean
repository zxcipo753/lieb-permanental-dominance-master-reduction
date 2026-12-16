module

public import LiebMasterReductionLean.FixedShape

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
def Box.total (b : Box) := b.major+b.d

structure Located (b : Box) (p : Point) (s L c d r u v : ℝ) : Prop where
  data : Data s L c d r u v
  inside : b.inside s d r
  hs : b.s.encloses p s
  hd : b.d.encloses p d
  hc : b.major.encloses p c
  hk : b.scale.encloses p (k s)

namespace Located
variable {b : Box} {p : Point} {s L c d r u v : ℝ}

theorem exists_point (hb : b.inside s d r) (h : Data s L c d r u v) (he : b.scaleCheck = true) :
    ∃ p, Located b p s L c d r u v := by
  obtain ⟨p,hs,hd⟩ := Box.point hb
  exact ⟨p,h,hb,hs,hd,Box.major_ok hd h.hc h.dp h.cap h.hunit, Box.scale_ok h.lo hb hs he⟩

variable (h : Located b p s L c d r u v)
include h

theorem hL : b.total.encloses p L := h.data.total ▸ h.hc.add h.hd
theorem hN : b.N.encloses p (L+k s) := h.hL.add h.hk
theorem ha : b.a.encloses p (coeff s) := Box.coeff_ok h.hs h.hk
theorem hH : b.height.encloses p (H s d) := Box.height_ok h.hs h.hd
theorem hK : b.load.encloses p (base s d) := h.hk.mul h.hH
theorem ap : 0 < coeff s := coeff_pos h.data.pos
theorem cp : 0 < c := by linarith only [h.data.hc]
theorem divisor : 0 < 1-2*d^2 := by nlinarith [h.data.dp,h.data.cap]
theorem ep : 0 < offset s c d := div_pos (by have := h.cp; have := h.ap; positivity) h.divisor
theorem bp : 0 < adjusted s c d := mul_pos h.data.dp h.ep
theorem ble : adjusted s c d ≤ coeff s := by
  rw [adjusted,offset,← mul_div_assoc,div_le_iff₀ h.divisor]
  linarith only [h.data.branch,congrArg (fun z => coeff s*z*d) h.data.total]
end Located

namespace Box

def excludes (b : Box) : Bool :=
  decide (0 ≤ ((one+two*b.a*b.total)*b.d-b.a).lo) ||
  (decide (740000000000 ≤ b.sl) && decide (1240000000000 ≤ b.total.lo))

theorem exclude_sound {b : Box} {p : Point} {s L c d r u v : ℝ}
    (h : Located b p s L c d r u v) (he : b.excludes = true) : False := by
  simp only [excludes,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with he|⟨hs,hl⟩
  · have ht := (((known_one p).add (((known_two p).mul h.ha).mul h.hL)).mul h.hd).sub h.ha
    exact (not_le.mpr h.data.branch) (sub_nonneg.mp ((val_nonneg.mpr he).trans ht.bounds.1))
  · have h₁ := (val_le.mpr hs).trans h.inside.1
    have h₂ := (val_le.mpr hl).trans h.hL.bounds.1
    rw [show val 740000000000 = 0.74 by norm_num [val,unit]] at h₁
    rw [show val 1240000000000 = 1.24 by norm_num [val,unit]] at h₂
    exact (h.data.upper h₁).not_ge h₂

end Box

end Fixed
end Lieb
