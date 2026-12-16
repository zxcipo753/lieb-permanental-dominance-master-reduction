module

public import LiebMasterReductionLean.Cycles
public import LiebMasterReductionLean.PairGrid

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

abbrev Index (b : ℕ) := Fin b × Fin 2
abbrev Table (b : ℕ) := Matrix (Index b) (Index b) ℝ
abbrev label : Index b ≃ Fin (b * 2) := finProdFinEquiv

def splitEquiv (b : ℕ) : Fin (b*2) × Fin 2 ≃ Fin b × Fin 4 :=
  ((label.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.refl _).prodCongr pairing)

def split (A : Pack 4 b) : Pack 2 (b*2) := A.submatrix (splitEquiv b) (splitEquiv b)

def p (A : Pack 4 b) (i : Index b) := packetP (split A) (label i)

def edgeLog (A : Pack 4 b) (i j : Index b) := valueLog (split A) {label i,label j} / 6

def budget (A : Pack 4 b) := valueLog (split A) Finset.univ

variable {A : Pack 4 b}
theorem reindex_split (A : Pack 4 b) : (split A).permanent = A.permanent :=
  perm_reindex _ _

theorem p_pos (hp : A.PosSemidef) (hu : ∀ r, A r r = 1) (i : Index b) : 0 < p A i :=
  lt_of_lt_of_le (show 0 < packetQ (split A) (label i) by simp [packetQ,block,split,hu])
    (packet_sandwich (A:=split A) (hp.submatrix _) _).2

theorem pos_all (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (i : Fin (b*2)) : 0 < packetP (split A) i := by
  obtain ⟨j,rfl⟩ := label.surjective i
  exact p_pos hp hu j

theorem matching_bound {A : Pack 2 b} (hA : A.PosSemidef) (hp : ∀ i, 0 < packetP A i)
    (g : Perm (Fin b)) (s t : Finset (Fin b)) (hs : ∀ i ∈ s, g i ∉ s)
    (ht : ∀ i ∈ s, i ∈ t ∧ g i ∈ t) :
    ∑ i ∈ s, valueLog A {i,g i} ≤ valueLog A t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa using valueLog_nonneg hA hp t
  | @insert i s hi ih =>
    have h0 := Finset.mem_insert_self i s
    have h1 := hs i h0
    have he : ({i,g i} : Finset (Fin b)) ⊆ t := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact (ht _ h0).1
      · exact (ht _ h0).2
    have hle := valueLog_union hA hp (s := {i,g i}) (t := t \ {i,g i}) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset he] at hle
    rw [Finset.sum_insert hi]
    refine (add_le_add le_rfl (ih _ ?_ ?_)).trans hle
    · exact fun j hj hj' => hs j (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hj')
    · intro j hj
      have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
      obtain ⟨ha,hb⟩ := ht j hj'
      have hij : j ≠ i := fun e => hi (e ▸ hj)
      have hji : j ≠ g i := fun e => h1 (e ▸ hj')
      have hgj : g j ≠ i := fun e => hs j hj' (e.symm ▸ h0)
      have hgg : g j ≠ g i := g.injective.ne hij
      simp [ha,hb,hij,hji,hgj,hgg]


theorem edgeLog_bound (hp : A.PosSemidef) (hu : ∀ r, A r r = 1)
    (g : Perm (Index b)) (s : Finset (Index b)) (hs : ∀ i ∈ s, g i ∉ s) :
    ∑ i ∈ s, edgeLog A i (g i) ≤ budget A / 6 := by
  let f := label.permCongr g
  have he (i : Index b) : f (label i) = label (g i) := by simp [f]
  have ht : ∀ i ∈ s.map label.toEmbedding, f i ∉ s.map label.toEmbedding := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simp only [Equiv.toEmbedding_apply,he,Finset.mem_map_equiv,Equiv.symm_apply_apply]
    exact hs j hj
  have hc := matching_bound (A:=split A) (hp.submatrix _) (pos_all hp hu) f _ Finset.univ ht
    (fun _ _ => by simp)
  rw [Finset.sum_map] at hc
  simp only [Equiv.toEmbedding_apply,he] at hc
  unfold edgeLog
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hc (by norm_num)

end Duo
end Lieb
