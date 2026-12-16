module

public import LiebMasterReductionLean.LevelCutCost

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Levels
open Real
open scoped Matrix.Norms.L2Operator
def validShape (x : ℝ) := 0.7825 ≤ x ∧ x ≤ 1

/-- The argument is the age since the vertex entered. At global
time n the vertex of level l contributes nothing if it is still absent. -/
def atTime (k : ℕ → ℝ) (l n : ℕ) : ℝ := if l ≤ n then k (n-l) else 0

theorem atTime_nonneg {k : ℕ → ℝ} (h : ∀ n, 0 ≤ k n) (l n : ℕ) : 0 ≤ atTime k l n :=
  ite_nonneg (h _) le_rfl

theorem atTime_self (k : ℕ → ℝ) (l n : ℕ) : atTime k l (l+n) = k n := by
  simp [atTime]

/-- An increasing concave lower gain at each age. Only scaled, shifted
copies of the chosen covariance schedule need to be summable. -/
structure Schedule where
  k : ℕ → ℝ
  F : ℝ → ℕ → ℝ → ℝ
  pos : ∀ n, 0 < k n
  mono : ∀ x, validShape x → ∀ n, MonotoneOn (F x n) (Set.Ici 0)
  concave : ∀ x, validShape x → ∀ n, ConcaveOn ℝ (Set.Ici 0) (F x n)
  finite : ∀ x, validShape x → ∀ a : ℝ, 0 ≤ a → ∀ i j : ℕ, Summable
    (fun n => mass n * F x n (a * atTime k j (i+n)))

namespace Schedule
variable (s : Schedule)

def J (x : ℝ) (i j : ℕ) (a : ℝ) :=
  ∑' n, mass n * s.F x n (a * atTime s.k j (i+n))

theorem time_nn (i j : ℕ) : 0 ≤ atTime s.k i j := atTime_nonneg (fun n => (s.pos n).le) _ _

theorem J_mono {x a b : ℝ} (hx : validShape x) (i j : ℕ) (ha : 0 ≤ a) (he : a ≤ b) :
    s.J x i j a ≤ s.J x i j b := by
  refine (s.finite x hx a ha i j).tsum_le_tsum (fun n => ?_) (s.finite x hx b (ha.trans he) i j)
  have hh := s.time_nn j (i+n)
  exact mul_le_mul_of_nonneg_left (s.mono x hx n (mul_nonneg ha hh) (mul_nonneg (ha.trans he) hh)
    (mul_le_mul_of_nonneg_right he hh)) (mass_pos n).le

theorem J_cancel (x a : ℝ) (i j d : ℕ) : s.J x (d+i) (d+j) a = s.J x i j a := by
  unfold J
  exact tsum_congr fun n => by simp [atTime,add_assoc,show d+(i+n)-(d+j) = i+n-j by omega]

/-- The two scalar estimates for the top and the two orientations
of an edge. The two endpoint shapes are independent. -/
structure Paid : Prop where
  top : ∀ x, validShape x → ∀ r, 0.831^2 ≤ r →
    Toll.A r ≤ s.J x 0 0 (max (√r) r)
  cross : ∀ m : ℕ, ∃ W D E : ℝ, 0 < W ∧
    (∀ x, validShape x → ∀ a : ℝ, 1 ≤ a →
      W + 0.19*log a ≤ s.J x m 0 (0.831*scale m^2*a)) ∧
    (∀ y, validShape y → ∀ L : ℝ, 1 ≤ L →
      D + E*log L ≤ s.J y 0 m (0.826*L/scale m^6)) ∧
    0.2 ≤ 0.988*W/scale m^3 ∧ 0.399 ≤ 0.988*W/scale m^3+D ∧ 0.5 ≤ 0.988*W/scale m^3+E
end Schedule

end Levels
end Lieb
