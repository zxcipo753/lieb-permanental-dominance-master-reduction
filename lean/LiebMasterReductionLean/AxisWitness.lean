module

public import LiebMasterReductionLean.RemoveAxes
public import LiebMasterReductionLean.OrbitPinch
public import LiebMasterReductionLean.OrbitRestrictions
public import LiebMasterReductionLean.EvenYoungCut

/-!
# Correlation witnesses with no coordinate vector in the range
-/

@[expose] public section
noncomputable section
open Matrix Equiv Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction

variable {n : ℕ} {A B : Square n} {H : Subgroup (Perm (Fin n))}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ H V}

theorem NoAxis.singular {i : Fin n} (ha : NoAxis A i) : A.det = 0 := by
  by_contra hd
  apply ha (A⁻¹ *ᵥ Pi.single i 1)
  rw [mulVec_mulVec,mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd),one_mulVec]

theorem NoAxis.rescale {w : Fin n → ℝ} (he : Rescaling A B w)
    (hw : ∀ j, (w j : ℂ) ≠ 0) {i : Fin n} (ha : NoAxis A i) : NoAxis B i := by
  intro x hx
  apply ha (fun k => x k / ((w k : ℂ) * w i))
  funext j
  calc
    _ = ((w j : ℂ) / w i) * (B *ᵥ x) j := by
      simp only [mulVec,dotProduct,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [he j k]
      field_simp [hw]
    _ = _ := by
      rw [hx]
      by_cases h : j = i
      · simp [h,hw]
      simp [h]

theorem rank_two_or_more (hp : A.PosSemidef)
    (hf : ¬ immanant ρ.character A ≤ A.permanent) : 2 ≤ A.rank := by
  by_contra! hr
  obtain ⟨x,y,he⟩ := Crossing.through_rank A
  apply hf
  refine (dominance_of_terms ρ hp (fun g => ?_)).2
  have ht : term A g = ∏ i, A i i := by
    simp only [term,he,Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [prod_mul_distrib,prod_mul_distrib]
    apply congrArg (_ * ·)
    apply Fintype.prod_equiv g
    intro i
    rw [show c i = c (g i) from Fin.ext (by omega)]
  rw [ht]
  exact prod_nonneg fun _ _ => hp.diag_nonneg

theorem Minimal.axis_witness [NeZero n] (h : Minimal H) (hi : ρ.IsIrreducible)
    (hp : A.PosSemidef) (hf : ¬ immanant ρ.character A ≤ A.permanent) :
    ∃ B : Square n, B.PosSemidef ∧ (∀ i, B i i = 1) ∧ (∀ i, NoAxis B i) ∧
      B.det = 0 ∧ 2 ≤ B.rank ∧ OrbitDiagonal H B ∧ ¬ immanant ρ.character B ≤ B.permanent := by
  obtain ⟨D,hd,hle,ht,ho⟩ := orbit_pinching H hp
  have hD : ¬ immanant ρ.character D ≤ D.permanent := by
    intro hle'
    apply hf
    refine le_trans (le_of_eq ?_) (hle'.trans hle)
    simp only [immanant,ht]
  obtain ⟨C,hc,ha,hoff,hf'⟩ := h.remove_axes hi hd hD
  obtain ⟨B,w,hb,hu,_,he⟩ := normalize_all hc
  have hw (i) : (w i : ℂ) ≠ 0 := by
    intro hz
    have hr (j) : C i j = 0 := by rw [he,hz,zero_mul,zero_mul]
    have ht (g : Perm (Fin n)) : term C g = 0 := prod_eq_zero (mem_univ i) (hr _)
    apply hf'
    rw [immanant,perm_rows]
    change _ ≤ ∑ g, term C g
    simp [ht]
  have hn (i) := (ha i).rescale he hw
  have hx : ¬ immanant ρ.character B ≤ B.permanent := fun hh => hf' (normalized_upper he hh)
  refine ⟨B,hb,hu,hn,(hn 0).singular,rank_two_or_more hb hx,?_,hx⟩
  intro i j hj
  have hij : i ≠ j := by rintro rfl; exact hj (MulAction.mem_orbit_self _)
  have h₀ := (hoff i j hij).trans (ho i j hj)
  rw [he i j] at h₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (hw j))).resolve_left (hw i)

end Lieb.Reduction
