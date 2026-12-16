module

public import LiebMasterReductionLean.Prices

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Reveal

variable {b : ℕ}

/-- A choice between the home column and one alternative in each row. -/
def allowed (g : Fin b → Fin b) : Finset (Perm (Fin b)) :=
  Finset.univ.filter fun p => ∀ i, p i = i ∨ p i = g i

def homes (s : Finset (Fin b)) (p : Perm (Fin b)) := s.filter fun i => p i = i

theorem allowed_apply {g : Fin b → Fin b} {p : Perm (Fin b)} (hp : p ∈ allowed g)
    (i : Fin b) (hne : p i ≠ i) : p i = g i :=
  ((Finset.mem_filter.mp hp).2 i).resolve_left hne

theorem same_moves {g : Fin b → Fin b} {p q : Perm (Fin b)}
    (hp : p ∈ allowed g) (hq : q ∈ allowed g) {s : Finset (Fin b)}
    (h : homes s p = homes s q) {i : Fin b} (hi : i ∈ s) : p i = q i := by
  have he : p i = i ↔ q i = i := by
    have hx := Finset.ext_iff.mp h i
    simpa [homes, hi] using hx
  by_cases hpi : p i = i
  · exact hpi.trans (he.mp hpi).symm
  exact (allowed_apply hp _ hpi).trans (allowed_apply hq _ (mt he.mpr hpi)).symm

/-- If all alternative arrows outside a set strictly decrease a rank,
the fixed points in the set determine the whole supported permutation. -/
theorem homes_injective (g : Fin b → Fin b) (s : Finset (Fin b)) (r : Fin b → ℕ)
    (hr : ∀ i ∉ s, g i ≠ i → r (g i) < r i) :
    Set.InjOn (homes s) ↑(allowed g) := by
  intro p hp q hq he
  by_contra hne
  let t := Finset.univ.filter fun i => p i ≠ q i
  have hm (i) : i ∈ t ↔ p i ≠ q i := by simp [t]
  have ht : t.Nonempty := by
    by_contra hem
    exact hne (Equiv.ext fun i => by_contra fun h => hem ⟨i,(hm i).mpr h⟩)
  obtain ⟨i,hi,hmax⟩ := t.exists_max_image r ht
  have hh (j) (hj : p j ≠ q j) : j ∉ s := fun h => hj (same_moves hp hq he h)
  have h₁ : p i ≠ q i := (hm i).mp hi
  have desc (j) (hj : p j ≠ q j) (hj' : j ≠ i) (hgi : g j = i) : False := by
    have hl := hr j (hh j hj) (hgi ▸ hj'.symm)
    rw [hgi] at hl
    exact hl.not_ge (hmax j ((hm j).mpr hj))
  by_cases hpi : p i = i
  · obtain ⟨j,hj⟩ := q.surjective i
    have hji : j ≠ i := fun e => h₁ (hpi.trans (e ▸ hj : q i = i).symm)
    exact desc j (fun h => hji (p.injective (h.trans (hj.trans hpi.symm)))) hji
      ((allowed_apply hq j (fun h => hji (h.symm.trans hj))).symm.trans hj)
  have hqi : q i = i := by
    by_contra h
    exact h₁ ((allowed_apply hp i hpi).trans (allowed_apply hq i h).symm)
  obtain ⟨j,hj⟩ := p.surjective i
  have hji : j ≠ i := fun e => hpi (e ▸ hj)
  exact desc j (fun h => hji (q.injective (h.symm.trans (hj.trans hqi.symm)))) hji
    ((allowed_apply hp j (fun h => hji (h.symm.trans hj))).symm.trans hj)

def partialWeight (d z : Fin b → ℝ) (s : Finset (Fin b)) (p : Perm (Fin b)) :=
  ∏ i ∈ s, if p i = i then d i else z i

theorem partial_sq (d z : Fin b → ℝ) (s : Finset (Fin b)) (p : Perm (Fin b)) :
    partialWeight d z s p ^ 2 =
      (∏ i ∈ homes s p, d i^2) * ∏ i ∈ s \ homes s p, z i^2 := by
  have e : s \ homes s p = s.filter (fun i => p i ≠ i) := by
    ext i
    simp [homes, and_congr_right_iff]
    exact Or.inl
  rw [partialWeight, Finset.prod_ite, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, e]
  rfl

theorem partial_sum (d z : Fin b → ℝ) (g : Fin b → Fin b)
    (s : Finset (Fin b)) (r : Fin b → ℕ)
    (hr : ∀ i ∉ s, g i ≠ i → r (g i) < r i) :
    ∑ p ∈ allowed g, partialWeight d z s p ^ 2 ≤ ∏ i ∈ s, (d i^2 + z i^2) := by
  rw [Finset.prod_add]
  refine Finset.sum_le_sum_of_injOn _ (homes_injective g s r hr) ?_
    (fun p _ => (partial_sq d z s p).le) ?_
  · intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · exact fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem sparse (d z : Fin b → ℝ) (g : Fin b → Fin b) :
    ∑ p ∈ allowed g, ∏ i, (if p i = i then d i else z i) ≤
      ∏ i, Real.sqrt (d i ^ 2 + z i ^ 2) := by
  let s := Finset.univ.filter fun i => i < g i
  have hs : ∀ i ∉ s, g i ≠ i → (g i).val < i.val := by
    intro i hi he
    simp [s] at hi
    exact lt_of_le_of_ne hi (mt Fin.ext he)
  have hc : ∀ i ∉ sᶜ, g i ≠ i → b - (g i).val < b - i.val := by
    intro i hi _
    simp [s] at hi
    omega
  have h := Real.sum_mul_le_sqrt_mul_sqrt (allowed g) (partialWeight d z s)
    (partialWeight d z sᶜ)
  simp only [partialWeight, Finset.prod_mul_prod_compl] at h
  refine h.trans ?_
  have hn (i) : 0 ≤ d i^2 + z i^2 := by positivity
  have h1 := Real.sqrt_le_sqrt (partial_sum d z g s Fin.val hs)
  have h2 := Real.sqrt_le_sqrt (partial_sum d z g sᶜ (fun i => b-i.val) hc)
  rw [Real.sqrt_prod s (fun i _ => hn i)] at h1
  rw [Real.sqrt_prod sᶜ (fun i _ => hn i)] at h2
  exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)).trans
    (Finset.prod_mul_prod_compl s _).le

end Reveal
end Lieb
