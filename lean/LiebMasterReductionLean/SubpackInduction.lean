module

public import LiebMasterReductionLean.SubpackJoin

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Subpack
open Real Barrier Nested Route
open scoped Matrix.Norms.L2Operator
variable {b d : ℕ} {A : Pack 4 b} {X : Lists d 4 b} {L : Matrix (Fin b) (Fin b) ℝ}
variable {S : Finset (Fin b)}
/-- The second alternative in the cut theorem, with the harmless
empty index set included to simplify the induction. -/
def Small : Prop :=
  ∀ d b : ℕ, ∀ X : Lists d 4 b,
    (∀ r, (Xᴴ*X) r r = 1) →
    ∀ L : Matrix (Fin b) (Fin b) ℝ, L.IsSymm → (∀ i j, 0 ≤ L i j) →
    (∀ i, L i i ≤ packetP (Xᴴ*X) i) → (∀ i j, i ≠ j → L i j ≤ reciprocal X i j) →
    ‖normalizedEdges (Xᴴ*X) L‖ ≤ 7/10 → (L.permanent : ℂ) ≤ (Xᴴ*X).permanent

theorem large (hc : Levels.Certified) (ih : ∀ k, k < b → NestedAt k)
    (hu : ∀ r, (Xᴴ*X) r r = 1) (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hd : ∀ i, L i i ≤ packetP (Xᴴ*X) i) (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    (h : Shape (Xᴴ*X) L) (he : ∀ i j, i ≠ j → L i j ≤ √(L i i * L j j))
    (hg : 0.7 < ‖edges L‖) : (L.permanent : ℂ) ≤ (Xᴴ*X).permanent := by
  have hp := posSemidef_conjTranspose_mul_self X
  have hb (S : Finset (Fin b)) (hh : S.card < b) :
      Z (edges L) S ≤ Levels.ratio (Xᴴ*X) L S :=
    ratio_piece h (price_bound (ih _ hh) hu hs hn hd hw h he)
  apply sufficient hp h
  by_cases hk : Levels.Linked (edges L)
  · obtain ⟨S,hl,ht⟩ := Levels.witness hc hp hu h hs hn he hk hg
    refine ht.trans ((mul_le_mul_of_nonneg_left (hb _ (smaller hl))
      (Levels.ratio_pos hp hu h S).le).trans (ratio_pair hp h S))
  obtain ⟨S,hl,hr,ht⟩ := missing_link hk
  have ha : S.card < b := by simpa using smaller hr
  rw [ht]
  exact (mul_le_mul (hb _ ha) (hb _ (smaller hl)) (Z_pos (edges_nn hn) _).le
    (Levels.ratio_pos hp hu h S).le).trans (ratio_pair hp h S)

theorem all_sizes (hc : Levels.Certified) (hl : Small) (b : ℕ) : NestedAt b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro d X
    dsimp only
    intro hu L hs hn hd hw h
    rcases h with ⟨ha,hb⟩|hop
    · have hx : Shape (Xᴴ*X) L := ⟨fun i => (ha i).1,fun i => (ha i).2.1,
        fun i => (ha i).2.2.1,fun i => (ha i).2.2.2,fun i j hij => (hb i j hij).2⟩
      rcases le_or_gt ‖edges L‖ 0.7 with ho|ho
      · exact hl d b X hu L hs hn hd hw ((Levels.norm_le_edges hx hs hn hd).trans
          (ho.trans (by norm_num)))
      exact large hc ih hu hs hn hd hw hx (fun i j hij => (hb i j hij).1) ho
    exact hl d b X hu L hs hn hd hw hop

theorem nested (hc : Levels.Certified) (hl : Small) : NestedCuts :=
  fun d b _ => all_sizes hc hl b d

end Subpack
end Lieb
