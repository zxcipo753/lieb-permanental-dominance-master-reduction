module

public import LiebMasterReductionLean.AbsoluteVector

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Reduction
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {H : Subgroup (Perm K)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem faithful_parts (e : I ⊕ J ≃ K) {p : H →* Perm I} {q : H →* Perm J}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (p g) (q g) x))
    (g h : H) (hg : p g = p h) (hh : q g = q h) : g = h := by
  apply Subtype.ext
  apply Perm.ext
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  rw [he,he,hg,hh]

theorem delete_parts [Nonempty I] (ih : UpperBelow (Fintype.card K))
    (e : I ⊕ J ≃ K) {p : H →* Perm I} {q : H →* Perm J}
    (he : ∀ (g : H) x, g.val (e x) = e (Equiv.sumCongr (p g) (q g) x))
    (ρ : Representation ℂ H V) {C : Matrix K K ℂ} (hp : C.PosSemidef)
    (hv : VectorAt p.range (C.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))) :
    immanant ρ.character C ≤ C.permanent := by
  let B := C.submatrix e e
  have hb := hp.submatrix e
  have ht (g : H) : term C g.val = term B (Equiv.sumCongr (p g) (q g)) := by
    rw [term,term,← Equiv.prod_comp e (fun r => C r (g.val r))]
    simp_rw [he]
    rfl
  rw [← Fintype.card_congr e] at ih
  rw [immanant,← perm_reindex C e]
  simp_rw [ht,term_sum]
  exact (vector_joint ρ (faithful_parts e he) (lower_degree ih _)
    (hb.submatrix Sum.inl) (hb.submatrix Sum.inr) hv).trans (cut_sum hb)

def action (H : Subgroup (Perm K)) (s : Set K)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) : H →* Perm s where
  toFun g := g.val.subtypePerm (hs g)
  map_one' := by ext i; rfl
  map_mul' := by intro g h; ext i; rfl

/-- Any nonempty invariant set may be deleted, without assumptions on the
number of orbits, on common quotients or on the irreducibility of the trace. -/
theorem delete_set (ih : UpperBelow (Fintype.card K)) {s : Set K} (hn : s.Nonempty)
    (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) (ρ : Representation ℂ H V)
    {A : Matrix K K ℂ} (hp : A.PosSemidef)
    (hv : VectorAt (action H s hs).range (A.submatrix ((↑) : s → K) ((↑) : s → K))) :
    immanant ρ.character A ≤ A.permanent := by
  have : Nonempty s := hn.to_subtype
  let q := action H sᶜ (fun g k => not_congr (hs g k))
  exact delete_parts ih (Equiv.Set.sumCompl s) (p:=action H s hs) (q:=q)
    (fun g x => by cases x <;> rfl) ρ hp hv

end Reduction
end Lieb
