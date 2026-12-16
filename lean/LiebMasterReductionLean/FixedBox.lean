module

public import LiebMasterReductionLean.FixedInverse

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
structure Box where
  sl : ℤ
  sh : ℤ
  dl : ℤ
  dh : ℤ
  rl : ℤ
  rh : ℤ

variable {a b x : ℝ}

/-- Interpolate without requiring nondegenerate intervals. -/
theorem interpolate (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, |t| ≤ 1 ∧ x = (a+b)/2+(b-a)/2*t := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · exact ⟨0,by simp,by linarith⟩
  have hp := sub_pos.mpr h
  refine ⟨(2*x-a-b)/(b-a),abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

theorem midpoint (m : ℤ) : |val m/2-val (m/2)| ≤ val 1 := by
  have h := div_bounds m (by decide : (0:ℤ) < 2)
  push_cast at h
  rw [val,val,val,div_right_comm,← sub_div,abs_div,abs_of_pos unit_pos,Int.cast_one]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) unit_pos.le

theorem coords {m n : ℤ} {t : ℝ} (ht : |t| ≤ 1)
    (he : x = (val m + val n)/2+(val n - val m)/2*t) :
    |x-(val ((m+n)/2)+val ((n-m)/2)*t)| ≤ val 2 := by
  have h₁ := midpoint (m+n)
  have h₂ := (Form.abs_prod (a:=val (n-m)/2-val ((n-m)/2)) ht).trans (midpoint (n-m))
  rw [val_add] at h₁
  rw [val_sub] at h₂
  rw [show val 2 = 2*val 1 by simp [val]; ring]
  exact abs_le.mpr ⟨by linarith only [he,abs_le.mp h₁,abs_le.mp h₂],
    by linarith only [he,abs_le.mp h₁,abs_le.mp h₂]⟩

namespace Box
def s (b : Box) : Form := ⟨(b.sl+b.sh)/2,(b.sh-b.sl)/2,0,2⟩
def d (b : Box) : Form := ⟨(b.dl+b.dh)/2,0,(b.dh-b.dl)/2,2⟩
def inside (b : Box) (s d r : ℝ) : Prop :=
  val b.sl ≤ s ∧ s ≤ val b.sh ∧ val b.dl ≤ d ∧ d ≤ val b.dh ∧ val b.rl ≤ r ∧ r ≤ val b.rh

theorem point {b : Box} {s d r : ℝ} (h : b.inside s d r) :
    ∃ p, b.s.encloses p s ∧ b.d.encloses p d := by
  obtain ⟨a,b',e⟩ := interpolate h.1 h.2.1
  obtain ⟨c,d',f⟩ := interpolate h.2.2.1 h.2.2.2.1
  refine ⟨⟨a,c,b',d'⟩,?_,?_⟩
  · simpa only [Form.encloses,Form.eval,Form.lin,Box.s,val_zero,zero_mul,add_zero] using coords b' e
  · simpa only [Form.encloses,Form.eval,Form.lin,Box.d,val_zero,zero_mul,add_zero] using coords d' f
end Box

end Fixed
end Lieb
