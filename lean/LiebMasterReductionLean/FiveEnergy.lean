module

public import LiebMasterReductionLean.FiveTerms

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Five

variable (a b c d e f g h i j : ℝ)

set_option maxHeartbeats 3000000 in
/-- A Cauchy bound on all pairs of distinct edges. -/
theorem all_pairs :
    adjacent a b c d e f g h i j + disjoint a b c d e f g h i j ≤ 9/20*(energy a b c d e f g h i j)^2 := by
  have hsq (s : ℝ) : 0 ≤ (a^2-s/10)^2 + (b^2-s/10)^2 + (c^2-s/10)^2 + (d^2-s/10)^2 +
    (e^2-s/10)^2 + (f^2-s/10)^2 + (g^2-s/10)^2 + (h^2-s/10)^2 +
    (i^2-s/10)^2 + (j^2-s/10)^2 := by positivity
  specialize hsq (energy a b c d e f g h i j)
  unfold adjacent disjoint energy at *
  linarith only [hsq]

set_option maxHeartbeats 3000000 in
/-- Squaring the five vertex energies controls the disjoint-edge terms. -/
theorem disjoint_bound :
    disjoint a b c d e f g h i j ≤ 3/10*(energy a b c d e f g h i j)^2 := by
  have hsq (s : ℝ) : 0 ≤ (a^2 + b^2 + c^2 + d^2 - 2*s/5)^2 +
    (a^2 + e^2 + f^2 + g^2 - 2*s/5)^2 +
    (b^2 + e^2 + h^2 + i^2 - 2*s/5)^2 +
    (c^2 + f^2 + h^2 + j^2 - 2*s/5)^2 +
    (d^2 + g^2 + i^2 + j^2 - 2*s/5)^2 := by positivity
  have hn : 0 ≤ adjacent a b c d e f g h i j := by unfold adjacent; positivity
  specialize hsq (energy a b c d e f g h i j)
  unfold adjacent disjoint energy at *
  linarith only [hsq,hn]

set_option maxHeartbeats 1500000 in
theorem small_energy
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hs : energy a b c d e f g h i j ≤ 27/50) :
    total a b c d e f g h i j < 11/5 := by
  have h5 : quints a b c d e f g h i j ≤ 9/4*(disjoint a b c d e f g h i j) := by
    unfold energy at hs
    apply quints_bound
    all_goals
      constructor
      · assumption
      · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
        linarith only [hs, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e,     sq_nonneg f, sq_nonneg g, sq_nonneg h, sq_nonneg i, sq_nonneg j]
  have hn : 0 ≤ energy a b c d e f g h i j := by unfold energy; positivity
  unfold total
  linarith only [hs, pow_le_pow_left₀ hn hs 2, all_pairs a b c d e f g h i j,
    disjoint_bound a b c d e f g h i j, triples_bound a b c d e f g h i j, quads_bound a b c d e f g h i j, h5]

end Five
end Lieb
