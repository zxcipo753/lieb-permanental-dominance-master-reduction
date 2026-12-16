module

public import LiebMasterReductionLean.DuoMatching

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Duo
open Real
variable {b : ℕ}

variable {A : Pack 4 b} {σ : Perm (Fin b)} {τ : Fin b → Perm (Fin 2)}

def lift (σ : Perm (Fin b)) (τ : Fin b → Perm (Fin 2)) : Perm (Index b) :=
  prodShear σ (fun i => if σ i = i then swap 0 1 else τ i)

theorem lift_apply (i : Fin b) (k : Fin 2) :
    lift σ τ (i,k) = (σ i,(if σ i = i then swap 0 1 else τ i) k) := rfl

theorem lift_ne (x : Index b) : x ≠ lift σ τ x := by
  rcases x with ⟨i,k⟩
  rw [lift_apply]
  intro h
  have he : σ i = i := (congrArg Prod.fst h).symm
  simp only [he,↓reduceIte] at h
  have h' : k = swap 0 1 k := congrArg Prod.snd h
  fin_cases k <;> exact absurd h' (by decide)

theorem shades (σ : Perm (Fin b)) (τ : Fin b → Perm (Fin 2)) :
    ∃ c : Index b → Fin 3, ∀ i, c i ≠ c (lift σ τ i) := by
  let f := label.permCongr (lift σ τ)
  have he (i : Index b) : f (label i) = label (lift σ τ i) := by simp [f]
  have hn : ∀ i ∈ Finset.univ, i ≠ f i := by
    intro i _
    obtain ⟨j,rfl⟩ := label.surjective i
    rw [he]
    exact label.injective.ne (lift_ne j)
  obtain ⟨c,hc⟩ := three_colours f _ hn
  refine ⟨c ∘ label,fun i => ?_⟩
  have h := hc (label i) (Finset.mem_univ _) (Finset.mem_univ _)
  rwa [he] at h

def pick (σ : Perm (Fin b)) (c : Index b → Fin 3) (k : Fin 3) (i : Index b) : Prop :=
  if σ i.1 = i.1 then i.2 = 0 else c i = k

theorem same_home (i : Fin b) : σ (σ i) = σ i ↔ σ i = i := σ.injective.eq_iff

theorem disjoint_pick {c : Index b → Fin 3} (hc : ∀ i, c i ≠ c (lift σ τ i))
    (k : Fin 3) (x : Index b) (h : pick σ c k x) : ¬ pick σ c k (lift σ τ x) := by
  rcases x with ⟨i,r⟩
  by_cases e : σ i = i
  · have hr : r = 0 := by simpa [pick,e] using h
    simp [pick,lift_apply,e,hr]
  have he : c (i,r) = k := by simpa [pick,e] using h
  unfold pick
  rw [show (lift σ τ (i,r)).1 = σ i by rfl,ite_eq_right (mt (same_home i).mp e),← he]
  exact Ne.symm (hc _)

end Duo
end Lieb
