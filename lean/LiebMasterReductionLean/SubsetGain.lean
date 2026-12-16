module

public import LiebMasterReductionLean.TraceRank

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I D : Type} [Fintype I] {A : Matrix D D ℂ}

theorem fixed_split (A : Matrix D D ℂ) (x y : I → D) (s : Set I) :
    ∑ t : Set I, minorValue A x y sᶜ tᶜ * minorValue A x y s t = mixed A x y := by
  have he : x ∘ Equiv.Set.sumCompl s = Sum.elim (restrictList x s) (restrictList x sᶜ) := by
    funext i
    cases i <;> rfl
  conv_rhs => rw [← mixed_reindex A x y (Equiv.Set.sumCompl s) (Equiv.refl I), he, mixed_split]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

abbrev Active (I : Type) := {s : Set I // s ≠ ∅}

theorem active_card : Fintype.card (Active I) = 2 ^ Fintype.card I - 1 := by
  change Fintype.card {s : Set I // ¬s = ∅} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_set]

def activeMap (p : Active I × Set I) : Set I × Set I := (p.1.val,p.2)

omit [Fintype I] in
theorem active_injective : Function.Injective (activeMap (I := I)) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Set I × Set I => p.2) h)

theorem active_off (hA : A.PosSemidef) (x y : I → D) (p : Active I × Set I)
    (z : Set I × Set I) (hz : z ∉ Set.range activeMap) :
    exchangeKernel A x y (activeMap p) z = 0 := by
  have h : z.1 = ∅ := by
    by_contra he
    exact hz ⟨(⟨z.1,he⟩,z.2),rfl⟩
  change minorValue A x x z.1ᶜ p.1.valᶜ * minorValue A y y p.2ᶜ z.2ᶜ = 0
  rw [h, Set.compl_empty]
  have e : minorValue A x x Set.univ p.1.valᶜ =
      star (minorValue A x x p.1.valᶜ Set.univ) := (mixed_star hA.isHermitian _ _).symm
  rw [e, minor_proper A x (by simpa using p.1.property), star_zero, zero_mul]

theorem split_gain (hA : A.PosSemidef) (x y : I → D) :
    ((Fintype.card (Active I) * ‖mixed A x y‖^2 : ℝ) : ℂ) ≤
      star (crossVector A x y ∘ activeMap) ⬝ᵥ
        (exchangeKernel A x y).submatrix activeMap activeMap *ᵥ (crossVector A x y ∘ activeMap) := by
  let s : Active I ⊕ Set I → Set I := Sum.elim Subtype.val id
  let z : Active I ⊕ Set I → I → D := Sum.elim (fun _ => x) (fun _ => y)
  let f := fun i => restrictList (z i) (s i)ᶜ
  let G := Matrix.of fun i j => mixed A (f i) (f j)
  have hg : G.PosSemidef := variable_kernel_psd hA (fun i => ↥((s i)ᶜ : Set I)) f
  let v := crossVector A x y ∘ activeMap
  have he : ∑ p : Active I × Set I, G (.inl p.1) (.inr p.2) * v p =
      (Fintype.card (Active I) : ℂ) * mixed A x y := by
    rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p _ => fixed_split A x y p.val
  have hm := joint_bound hg v
  rw [he, norm_mul, Complex.norm_natCast, mul_pow, sq (↑(Fintype.card (Active I)) : ℝ),
    mul_assoc, Complex.ofReal_mul, Complex.ofReal_natCast] at hm
  have hk : jointKernel G = (exchangeKernel A x y).submatrix activeMap activeMap := rfl
  rw [hk] at hm
  have hq := ((exchange_psd hA x y).submatrix activeMap).dotProduct_mulVec_nonneg v
  by_cases hz : Fintype.card (Active I) = 0
  · rw [hz, Nat.cast_zero, zero_mul, Complex.ofReal_zero]
    exact hq
  have ht := Complex.re_le_re hm
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.ofReal_re] at ht
  exact (cast_mono (le_of_mul_le_mul_left ht (by exact_mod_cast Nat.pos_of_ne_zero hz))).trans
    (real_cast hq).le

/-- All nonempty source subsets can be counted together, since each
contributes the full cross permanent to the trace. -/
theorem permanent_gain (hA : A.PosSemidef) (x y : I → D) :
    mixed A x x * mixed A y y + ((↑(2 ^ Fintype.card I - 1 : ℕ) * ‖mixed A x y‖^2 : ℝ) : ℂ)
      ≤ mixed A (Sum.elim x y) (Sum.elim x y) := by
  have hm := exchange_psd hA x y
  let w := Function.update (crossVector A x y) (∅,∅) 0
  have hc := subform_bound hm w activeMap active_injective (active_off hA x y)
  have he : w ∘ activeMap = crossVector A x y ∘ activeMap := by
    funext p
    exact Function.update_of_ne (show activeMap p ≠ (∅,∅) from
      fun h => p.1.property (congrArg Prod.fst h)) _ _
  rw [he] at hc
  rw [exchange_identity hA.isHermitian, peel_axis hm.isHermitian _ _ (no_exchange_off hA x y),
    ← active_card]
  refine add_le_add (le_of_eq ?_) ((split_gain hA x y).trans hc)
  simp [crossVector, exchangeKernel, minor_empty, minor_univ]

theorem packet_permanent_gain {a : ℕ} {A : Pack a 2} (hA : A.PosSemidef) :
    (block A 0 0).permanent * (block A 1 1).permanent +
      ((↑(2^a - 1 : ℕ) * ‖(block A 0 1).permanent‖^2 : ℝ) : ℂ) ≤ A.permanent := by
  have h := permanent_gain hA (Prod.mk (0 : Fin 2)) (Prod.mk (1 : Fin 2))
  rw [mixed_eq, mixed_eq, mixed_eq, Fintype.card_fin] at h
  exact h.trans (mixed_self A (twoLists a)).le

end Lieb
