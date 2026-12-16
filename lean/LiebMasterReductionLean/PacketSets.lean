module

public import LiebMasterReductionLean.SubsetGain
public import LiebMasterReductionLean.TwoPackets

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ}

def subroots (s : Finset (Fin b)) (p : ↥s × Fin a) := (p.1.val,p.2)

def packetValue (A : Pack a b) (s : Finset (Fin b)) : ℝ :=
  (mixed A (subroots s) (subroots s)).re

theorem value_nonneg {A : Pack a b} (hA : A.PosSemidef) (s : Finset (Fin b)) :
    0 ≤ packetValue A s := by
  rw [packetValue, mixed_eq]
  exact (Complex.nonneg_iff.mp (permanent_nonneg (hA.submatrix _))).1

theorem value_empty (A : Pack a b) : packetValue A ∅ = 1 := by
  simp [packetValue, mixed_eq, permanent_isEmpty]

theorem value_univ (A : Pack a b) : packetValue A Finset.univ = A.permanent.re := by
  let e : ↥(Finset.univ : Finset (Fin b)) ≃ Fin b :=
    ⟨Subtype.val,fun i => ⟨i,Finset.mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  exact congrArg Complex.re (mixed_self A (e.prodCongr (Equiv.refl _)))

theorem value_single (A : Pack a b) (i : Fin b) :
    packetValue A {i} = packetP A i := by
  let f : Fin a ≃ ↥({i} : Finset (Fin b)) × Fin a :=
    ⟨fun r => (⟨i,by simp⟩,r), Prod.snd, fun _ => rfl, fun ⟨⟨k,hk⟩,_⟩ => by
      simp only [Finset.mem_singleton] at hk
      subst k
      rfl⟩
  rw [packetValue, ← mixed_reindex A _ _ f f, mixed_eq]
  rfl

theorem value_union {A : Pack a b} (hA : A.PosSemidef) {s t : Finset (Fin b)}
    (h : Disjoint s t) : packetValue A s * packetValue A t ≤ packetValue A (s ∪ t) := by
  let e := (Equiv.sumProdDistrib (↥s) (↥t) (Fin a)).symm.trans
    ((Equiv.Finset.union s t h).prodCongr (Equiv.refl _))
  have he : subroots (s ∪ t) ∘ e = Sum.elim (subroots s) (subroots t) := by
    funext z
    cases z <;> rfl
  have hs : 0 ≤ mixed A (subroots s) (subroots s) := by
    rw [mixed_eq]
    exact permanent_nonneg (hA.submatrix _)
  have hx := Complex.re_le_re (cut hA (subroots s) (subroots t))
  rw [Complex.mul_re, ← (Complex.nonneg_iff.mp hs).2, zero_mul, sub_zero,
    ← he, mixed_reindex] at hx
  exact hx

theorem value_product {A : Pack a b} (hA : A.PosSemidef) (s : Finset (Fin b)) :
    ∏ i ∈ s, packetP A i ≤ packetValue A s := by
  induction s using Finset.induction_on with
  | empty => simp [value_empty]
  | @insert i s h ih =>
    rw [Finset.prod_insert h, ← Finset.singleton_union, ← value_single]
    exact (mul_le_mul_of_nonneg_left ih (value_nonneg hA _)).trans
      (value_union hA (Finset.disjoint_singleton_left.mpr h))

def pairBlock (A : Pack a b) (i j : Fin b) : Pack a 2 :=
  let f := fun z : Fin 2 × Fin a => (![i,j] z.1,z.2)
  A.submatrix f f

theorem pairBlock_psd {A : Pack a b} (hA : A.PosSemidef) (i j : Fin b) :
    (pairBlock A i j).PosSemidef := hA.submatrix _

theorem value_pair (A : Pack a b) {i j : Fin b} (h : i ≠ j) :
    packetValue A {i,j} = (pairBlock A i j).permanent.re := by
  let f : Fin 2 → ↥({i,j} : Finset (Fin b)) := fun k => ⟨![i,j] k, by fin_cases k <;> simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have he := congrArg Subtype.val hxy
      fin_cases x <;> fin_cases y <;> simp [f,h,h.symm] at he ⊢
    · rintro ⟨k,hk⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  let e := (Equiv.ofBijective f hf).prodCongr (Equiv.refl (Fin a))
  rw [packetValue, ← mixed_reindex A _ _ e e, mixed_eq]
  rfl

end Lieb
