module

public import LiebMasterReductionLean.SubpackShape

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
open Levels

theorem ratio_pair (hp : A.PosSemidef) (h : Shape A L) (S : Finset (Fin b)) :
    Levels.ratio A L S * Levels.ratio A L Sᶜ ≤ Levels.ratio A L Finset.univ := by
  rw [Levels.ratio,Levels.ratio,Levels.ratio,div_mul_div_comm,Finset.prod_mul_prod_compl]
  have he := value_union hp (disjoint_compl_right (a:=S))
  rw [Finset.union_compl] at he
  exact div_le_div_of_nonneg_right he (Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (h.lower i))

theorem ratio_piece (h : Shape A L) (he : part L S ≤ packetValue A S) :
    Z (edges L) S ≤ Levels.ratio A L S := by
  rw [scaled h] at he
  exact (le_div_iff₀ (Finset.prod_pos (s:=S) fun i _ => zero_lt_one.trans_le (h.lower i))).mpr
    (by rwa [mul_comm])

theorem sufficient (hp : A.PosSemidef) (h : Shape A L)
    (he : (1+edges L).permanent ≤ Levels.ratio A L Finset.univ) :
    (L.permanent : ℂ) ≤ A.permanent := by
  rw [Levels.ratio,value_univ,le_div_iff₀ (Finset.prod_pos fun i _ => zero_lt_one.trans_le (h.lower i)),
    mul_comm,← Route.scaled_perm h] at he
  exact (cast_mono he).trans (real_cast (permanent_nonneg hp)).le

theorem missing_link (hk : ¬Linked (edges L)) :
    ∃ S : Finset (Fin b), S.Nonempty ∧ Sᶜ.Nonempty ∧
      (1+edges L).permanent = Z (edges L) S * Z (edges L) Sᶜ := by
  unfold Linked at hk
  push Not at hk
  obtain ⟨S,hs,ht,he⟩ := hk
  refine ⟨S,hs,ht,Barrier.factor (H:=S) ?_⟩
  intro i hi j hj
  rw [Matrix.add_apply,one_apply_ne (by rintro rfl; contradiction),he _ hi _ hj,add_zero]

theorem smaller (hs : S.Nonempty) : Sᶜ.card < b := by
  have he := Finset.card_pos.mpr hs
  have hh := Finset.card_le_univ S
  rw [Fintype.card_fin] at hh
  rw [Finset.card_compl,Fintype.card_fin]
  omega

end Subpack
end Lieb
