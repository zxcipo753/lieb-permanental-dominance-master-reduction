module

public import LiebMasterReductionLean.BinaryConjugation

/-!
# Combining three index-two comparisons over a Klein four quotient
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Binary
open Inertia

variable {G Q : Type} [Group G] [Group Q] [IsKleinFour Q]

def line (π : G →* Q) (t : Q) : Subgroup G where
  carrier := {g | π g = 1 ∨ π g = t}
  one_mem' := Or.inl (map_one π)
  mul_mem' {g h} hg hh := by
    change π (g*h) = 1 ∨ π (g*h) = t
    rcases hg with hg|hg <;> rcases hh with hh|hh <;>
      simp [map_mul,hg,hh,IsKleinFour.mul_self]
  inv_mem' {g} hg := by
    change π g⁻¹ = 1 ∨ π g⁻¹ = t
    rw [map_inv,IsKleinFour.inv_eq_self]
    exact hg

def lineSign (π : G →* Q) (t : Q) (g : line π t) : ℂ :=
  if π g.val = 1 then 1 else -1

theorem positive_line (π : G →* Q) (t : Q) : Positive (lineSign π t) := by
  unfold Positive
  convert posSemidef_vecMulVec_star_self (lineSign π t) using 1
  ext i j
  simp only [of_apply,vecMulVec_apply,Pi.star_apply,lineSign,Subgroup.coe_mul,
    Subgroup.coe_inv,map_mul,map_inv,mul_inv_eq_one]
  by_cases hi : π i.val = 1
  · simp [hi]
  by_cases hj : π j.val = 1
  · simp [hj,hi,Ne.symm hi]
  have he : π j.val = π i.val := ((show π j.val = 1 ∨ π j.val = t from
    j.property).resolve_left hj).trans ((show π i.val = 1 ∨ π i.val = t from
      i.property).resolve_left hi).symm
  simp [he,hi]

variable [Fintype G] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : G →* Perm I} {q : G →* Perm J} {χ : G → ℂ}

omit [IsKleinFour Q] [Fintype G] [Fintype I] [DecidableEq I] in
private theorem factor_sign {π : G →* Q} (hk : p.ker ≤ π.ker) (g h : G) (he : p g = p h) :
    π g = π h := by
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  exact MonoidHom.mem_ker.mp (hk (MonoidHom.mem_ker.mpr (by simp [he])))

theorem line_bound (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hc : ∀ x y, χ (x*y*x⁻¹) = χ y) (hn : χ 1 ≠ 0) (hp : Positive χ)
    (hs : Separated p q χ) {π : G →* Q} (hk : π.ker = p.ker ⊔ q.ker)
    (hl : ∀ L : Subgroup (Perm I), Upper L) (hr : ∀ L : Subgroup (Perm J), Upper L)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (t : Q) (ht : t ≠ 1) :
    (∑ g, (if π g = 1 then (1:ℂ) else if π g = t then 3 else 0) *
      (χ g * (term A (p g) * term B (q g)))) ≤ χ 1 * (A.permanent * B.permanent) := by
  let T := line π t
  let f (g : G) := χ g * (term A (p g) * term B (q g))
  have hle : π.ker ≤ T := fun _ hg => Or.inl (MonoidHom.mem_ker.mp hg)
  have hi := on_line hc hn hs hk T hle (fun u g hg => by
    have he : π g.val = t := (show π g.val = 1 ∨ π g.val = t from g.property).resolve_left hg
    rw [he]
    exact u.property)
  have hi' := hi.symm (fun x y => hc x.val y.val)
  have hh : (∑ g : T, (2 - lineSign π t g) * f g.val) ≤
      χ 1 * (A.permanent * B.permanent) := by
    refine weighted (p := p.comp T.subtype) (q := q.comp T.subtype)
      (fun _ _ h₁ h₂ => Subtype.ext (hf _ _ h₁ h₂)) hi hi' (hp.pull T.subtype)
      (positive_line π t) (by simp [lineSign]) ?_ ?_ (hl _) (hr _) ha hb
    · intro g h he
      unfold lineSign
      rw [factor_sign (π := π) (p := p) (by rw [hk]; exact le_sup_left) g.val h.val he]
    · intro g h he
      unfold lineSign
      rw [factor_sign (π := π) (p := q) (by rw [hk]; exact le_sup_right) g.val h.val he]
  refine le_trans (le_of_eq ?_) hh
  let F (g : G) := (2 - (if π g = 1 then (1:ℂ) else -1)) * f g
  change _ = ∑ g : T, F g.val
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ T))
    (by intro g; simp : ∀ g, g ∈ Finset.univ.filter (· ∈ T) ↔ g ∈ T) F,Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he : g ∈ T ↔ π g = 1 ∨ π g = t := Iff.rfl
  by_cases h : π g = 1
  · norm_num [he,h,F,f]
  by_cases hx : π g = t
  · norm_num [he,hx,ht,F,f]
  simp [he,h,hx]

omit [Fintype G] in
theorem sum_lines [Fintype Q] (π : G →* Q) (g : G) :
    ∑ t ∈ Finset.univ.erase (1:Q),
      (if π g = 1 then (1:ℂ) else if π g = t then 3 else 0) = 3 := by
  by_cases h : π g = 1
  · simp [h,Finset.card_erase_of_mem]
  simp [h]

theorem klein_bound [Fintype Q] (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (hc : ∀ x y, χ (x*y*x⁻¹) = χ y) (hn : χ 1 ≠ 0) (hp : Positive χ)
    (hs : Separated p q χ) {π : G →* Q} (hk : π.ker = p.ker ⊔ q.ker)
    (hl : ∀ L : Subgroup (Perm I), Upper L) (hr : ∀ L : Subgroup (Perm J), Upper L)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (∑ g, χ g * (term A (p g) * term B (q g))) ≤ χ 1 * (A.permanent * B.permanent) := by
  have hh := Finset.sum_le_sum (s := Finset.univ.erase (1:Q)) fun t ht =>
    line_bound hf hc hn hp hs hk hl hr ha hb t (Finset.mem_erase.mp ht).1
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,IsKleinFour.card_four',nsmul_eq_mul] at hh
  simp only [← Finset.sum_mul,sum_lines,← Finset.mul_sum] at hh
  norm_num only [show (4:ℕ)-1 = 3 by decide,Nat.cast_ofNat] at hh
  exact (mul_le_mul_iff_right₀ (show (0:ℂ) < 3 by norm_num)).mp hh

end Lieb.Reduction.Binary

namespace Lieb.Reduction
open Inertia

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Nonempty K] {H : Subgroup (Perm K)}

theorem Minimal.no_klein [Nonempty I] [Nonempty J] (h : Minimal H)
    (e : I ⊕ J ≃ K) {p : H →* Perm I} {q : H →* Perm J}
    (he : ∀ (g : H) z, g.val (e z) = e (sumCongr (p g) (q g) z)) :
    ¬ IsKleinFour (H ⧸ (p.ker ⊔ q.ker)) := by
  intro hk
  apply h.failure
  intro W _ _ _ σ hi C hp
  by_contra hx
  let N := p.ker ⊔ q.ker
  obtain ⟨U,_,_,_,τ,m,hτ,_,_,h₂⟩ := homogeneous N h hi hp hx
  have hf := faithful_parts e he
  have hs := Binary.separated (χ := σ.character) hf τ hτ h₂
  have ih := h.degree
  rw [← Fintype.card_congr e,Fintype.card_sum] at ih
  have hl := ih I (Nat.lt_add_of_pos_right Fintype.card_pos)
  have hr := ih J (Nat.lt_add_of_pos_left Fintype.card_pos)
  let B := C.submatrix e e
  have hb := hp.submatrix e
  have ht (g : H) : term C g.val = term B (Equiv.sumCongr (p g) (q g)) := by
    rw [term,term,← Equiv.prod_comp e (fun r => C r (g.val r))]
    simp_rw [he]
    rfl
  have hd := degree_pos σ hi
  have hh := Binary.klein_bound hf (fun x y => Representation.char_conj σ y x) hd.ne' (character_facts σ).1 hs
    (π := QuotientGroup.mk' N) (QuotientGroup.ker_mk' N) hl hr
    (hb.submatrix Sum.inl) (hb.submatrix Sum.inr)
  apply hx
  rw [immanant,← perm_reindex C e]
  simp_rw [ht,term_sum]
  refine le_trans ?_ (cut_sum hb)
  rw [inv_mul_le_iff₀ hd]
  exact hh

theorem Minimal.no_klein_part (h : Minimal H) {s : Set K} (hn : s.Nonempty)
    (hc : sᶜ.Nonempty) (hs : ∀ (g : H) k, g.val k ∈ s ↔ k ∈ s) :
    ¬ IsKleinFour (H ⧸ ((action H s hs).ker ⊔
      (action H sᶜ (fun g i => not_congr (hs g i))).ker)) := by
  have : Nonempty s := hn.to_subtype
  have : Nonempty ↥sᶜ := hc.to_subtype
  exact h.no_klein (Equiv.Set.sumCompl s) (fun g z => by cases z <;> rfl)

end Lieb.Reduction
