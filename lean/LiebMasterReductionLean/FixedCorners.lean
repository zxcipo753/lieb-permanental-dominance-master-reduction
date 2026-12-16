module

public import LiebMasterReductionLean.FixedBox
public import LiebMasterReductionLean.QuadraticLog

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open WeakAxis

def Floor (g z m : ℝ) : Prop := 0 ≤ g ∧ 0 ≤ z ∧ m ≤ P g z

namespace Floor
variable {g z m G Z M a b : ℝ}

theorem weaken (h : Floor g z m) (hg : g ≤ G) (hz : z ≤ Z) (hm : M ≤ m) :
    Floor G Z M :=
  ⟨h.1.trans hg,h.2.1.trans hz,hm.trans (h.2.2.trans (P_mono h.1 h.2.1 hg hz))⟩

theorem mix (h : Floor g z m) (k : Floor G Z M) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    Floor (a*g+b*G) (a*z+b*Z) (a*m+b*M) :=
  ⟨add_nonneg (mul_nonneg ha h.1) (mul_nonneg hb k.1),
    add_nonneg (mul_nonneg ha h.2.1) (mul_nonneg hb k.2.1),
    (add_le_add (mul_le_mul_of_nonneg_left h.2.2 ha)
      (mul_le_mul_of_nonneg_left k.2.2 hb)).trans
      (P_concave h.1 h.2.1 k.1 k.2.1 ha hb he)⟩

end Floor

def safe (g z m : Form) (s d : ℝ) :=
  Floor (g.lin s d-val g.e) (z.lin s d-val z.e) (m.lin s d+val m.e)

variable {g z m : Form} {s d : ℝ}

theorem across_s (h : safe g z m (-1) d) (k : safe g z m 1 d) (hs : |s| ≤ 1) :
    safe g z m s d := by
  have h₁ := abs_le.mp hs
  have h₂ := Floor.mix h k (show 0 ≤ (1-s)/2 by linarith)
    (show 0 ≤ (1+s)/2 by linarith) (by ring)
  unfold safe
  convert h₂ using 1 <;> unfold Form.lin <;> ring

theorem across_d (h : safe g z m s (-1)) (k : safe g z m s 1) (hd : |d| ≤ 1) :
    safe g z m s d := by
  have h₁ := abs_le.mp hd
  have h₂ := Floor.mix h k (show 0 ≤ (1-d)/2 by linarith)
    (show 0 ≤ (1+d)/2 by linarith) (by ring)
  unfold safe
  convert h₂ using 1 <;> unfold Form.lin <;> ring

theorem four_corners {G Z M : ℝ} {p : Point}
    (hg : g.encloses p G) (hz : z.encloses p Z) (hm : m.encloses p M)
    (h₀₀ : safe g z m (-1) (-1)) (h₀₁ : safe g z m (-1) 1)
    (h₁₀ : safe g z m 1 (-1)) (h₁₁ : safe g z m 1 1) : Floor G Z M := by
  have h := across_s (across_d h₀₀ h₀₁ p.hd) (across_d h₁₀ h₁₁ p.hd) p.hs
  unfold safe at h
  unfold Form.encloses Form.eval at hg hz hm
  refine h.weaken ?_ ?_ ?_
  · linarith only [abs_le.mp hg]
  · linarith only [abs_le.mp hz]
  · linarith only [abs_le.mp hm]

end Fixed
end Lieb
