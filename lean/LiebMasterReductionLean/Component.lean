module

public import LiebMasterReductionLean.Omitted

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I J : Type} [Fintype I] [Fintype J]

theorem subform_bound {M : Matrix I I ℂ} (hM : M.PosSemidef)
    (v : I → ℂ) (e : J → I) (he : Function.Injective e)
    (hz : ∀ j i, i ∉ Set.range e → M (e j) i = 0) :
    star (v ∘ e) ⬝ᵥ M.submatrix e e *ᵥ (v ∘ e) ≤ star v ⬝ᵥ M *ᵥ v := by
  let w (i : I) := if i ∈ Set.range e then (0 : ℂ) else v i
  have hw (i : J) : w (e i) = 0 := ite_eq_left (Set.mem_range_self i)
  have ho (i : I) (hi : i ∉ Set.range e) : w i = v i := ite_eq_right hi
  have hm (i : I) (hi : i ∉ Set.range e) : (M *ᵥ v) i = (M *ᵥ w) i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      change M i (e k) * v (e k) = M i (e k) * w (e k)
      rw [← hM.isHermitian.apply i (e k), hz k i hi, star_zero, zero_mul, zero_mul]
    · rw [ho j hj]
  have hm' (i : J) : (M.submatrix e e *ᵥ (v ∘ e)) i = (M *ᵥ v) (e i) :=
    Fintype.sum_of_injective e he _ (fun j => M (e i) j * v j)
      (fun j hj => by rw [hz i j hj, zero_mul]) (fun _ => rfl)
  have hq : star (v ∘ e) ⬝ᵥ M.submatrix e e *ᵥ (v ∘ e) =
      star v ⬝ᵥ M *ᵥ v - star w ⬝ᵥ M *ᵥ w := by
    rw [dotProduct, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro i hi
      rw [Pi.star_apply, Pi.star_apply, ho i hi, hm i hi, sub_self]
    · intro i
      simp only [Pi.star_apply, Function.comp_apply, hw, star_zero, zero_mul, sub_zero, hm']
  rw [hq]
  exact sub_le_self _ (hM.dotProduct_mulVec_nonneg _)

variable {n : ℕ} {D : Type} {A : Matrix D D ℂ}

omit [Fintype I] in
theorem single_minor (A : Matrix D D ℂ) (x y : I → D) (i j : I) :
    minorValue A x y {i} {j} = A (x i) (y j) := by
  let f (k : I) := (Equiv.Set.singleton.{1} k).symm
  rw [minorValue, ← mixed_reindex _ _ _ (f i) (f j), mixed_eq,
    permanent_eq_elem_of_subsingleton _ PUnit.unit]
  rfl

theorem comp_minor (A : Matrix D D ℂ) (x : Fin (n+1) → D) (i j : Fin (n+1)) :
    minorValue A x x {i}ᶜ {j}ᶜ = omitted (A.submatrix x x) i j := by
  let f (k : Fin (n+1)) : Fin n ≃ (↥({k}ᶜ : Set (Fin (n+1)))) := finSuccAboveEquiv k
  rw [minorValue, ← mixed_reindex _ _ _ (f i) (f j), mixed_eq]
  rfl

theorem comp_one (i : I) (s : Set I)
    (h : Fintype.card (↥(sᶜ : Set I)) = Fintype.card (↥({i}ᶜ : Set I))) :
    ∃ j, s = {j} := by
  rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_congr
    (Equiv.Set.singleton.{1} i), Fintype.card_unique (α := PUnit.{1})] at h
  have hle : Fintype.card (↥s) ≤ Fintype.card I := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have he : Fintype.card (↥s) = 1 := by omega
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp he
  exact ⟨j, Set.ext fun k => ⟨fun hk => congrArg Subtype.val (hj ⟨k,hk⟩),
    fun hk => (Set.mem_singleton_iff.mp hk).symm ▸ j.property⟩⟩

def singleAxes (z : I × I) : Set I × Set I := ({z.1}, {z.2})

omit [Fintype I] in
theorem singleAxes_injective : Function.Injective (singleAxes (I := I)) :=
  fun _ _ h => Prod.ext (Set.singleton_injective (congrArg Prod.fst h))
    (Set.singleton_injective (congrArg Prod.snd h))

theorem first_exchange_off (A : Matrix D D ℂ) (x y : I → D) (z : I × I)
    (w : Set I × Set I) (hw : w ∉ Set.range singleAxes) :
    exchangeKernel A x y (singleAxes z) w = 0 := by
  change minorValue A x x w.1ᶜ {z.1}ᶜ * minorValue A y y {z.2}ᶜ w.2ᶜ = 0
  by_cases h : Fintype.card (↥(w.1ᶜ : Set I)) = Fintype.card (↥({z.1}ᶜ : Set I))
  · obtain ⟨i,hi⟩ := comp_one _ _ h
    refine mul_eq_zero_of_right _ (mixed_zero _ _ _ fun e => ?_)
    obtain ⟨j,hj⟩ := comp_one z.2 w.2 e.symm
    exact hw ⟨(i,j),Prod.ext hi.symm hj.symm⟩
  exact mul_eq_zero_of_left (mixed_zero _ _ _ h) _

end Lieb
