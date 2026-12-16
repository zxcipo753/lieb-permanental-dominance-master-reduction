module

public import LiebMasterReductionLean.FixedSignal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
namespace Envelope
variable {e : Envelope} {s L c d r u v x y : ℝ} {more : Bool}

theorem bounded.range (hx : e.bounded more s L c d x) (hy : e.bounded more s L c d y)
    (hl : x ≤ r) (hh : r ≤ y) : e.bounded more s L c d r := by
  obtain ⟨t,ht,hr⟩ := interpolate hl hh
  let a := (1-t)/2
  let b := (1+t)/2
  have ha : 0 ≤ a := by unfold a; linarith only [abs_le.mp ht]
  have hb : 0 ≤ b := by unfold b; linarith only [abs_le.mp ht]
  have he : a+b = 1 := by unfold a b; ring
  have hG : a*G s L d x + b*G s L d y = G s L d r := by rw [hr]; unfold a b G; ring
  have hZ : a*Z more s L d x + b*Z more s L d y = Z more s L d r := by
    rw [hr]; unfold a b Z; split
    · unfold extra; ring
    · unfold signal; ring
  have h₁ := hx.1.mix hy.1 ha hb he
  have h₂ := hx.2.mix hy.2 ha hb he
  rw [hG,hZ] at h₁ h₂
  refine ⟨?_,?_⟩
  · refine h₁.weaken le_rfl le_rfl (le_of_eq ?_)
    rw [hr]; unfold a b; ring
  · refine h₂.weaken le_rfl le_rfl (le_of_eq ?_)
    rw [hr]; unfold Cap.limit a b; split <;> ring

theorem bounded.success {b : Box} {p : Point} (h : Located b p s L c d r u v)
    (he : Good e b) (hf : e.bounded more s L c d r) : Success s L c d r u v := by
  right
  have hz : Z more s L d r ≤ coeff s^2*max (signal s L d r) (extra s L d r) := by
    unfold Z
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    split
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h₁ := penalty_bound h he
  have h₂ : e.constant s c d+e.common s*r+e.rate s c d*v ≤ P (G s L d r) (Z more s L d r) := by
    rcases le_total 0 (e.rate s c d) with hw|hw
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left (Cap.bound h he.hc) hw) _).trans hf.2.2.2
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hw h.data.hv)).trans hf.1.2.2
  exact h₁.trans (h₂.trans (P_mono hf.1.1 hf.1.2.1 le_rfl hz))

end Envelope

end Fixed
end Lieb
