module

public import LiebMasterReductionLean.LowSpectralNorm
public import LiebMasterReductionLean.BarrierRows
public import LiebMasterReductionLean.ReciprocalGain
public import LiebMasterReductionLean.FirstTrace
public import LiebMasterReductionLean.PacketSets

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical Matrix.Norms.L2Operator
namespace Lieb

namespace Low
open Real

section PermanentMinors
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Extend a permutation of `{k : I // k ≠ i}` to `I` by fixing `i`. -/
def extendPerm (i : I) (g : Perm {k : I // k ≠ i}) : Perm I where
  toFun k := if hk : k = i then i else (g ⟨k, hk⟩).val
  invFun k := if hk : k = i then i else (g.symm ⟨k, hk⟩).val
  left_inv k := by
    by_cases hk : k = i
    · subst hk; simp
    · simp only [hk, dite_false]
      have hne : (g ⟨k, hk⟩).val ≠ i := (g ⟨k, hk⟩).property
      simp [hne]
  right_inv k := by
    by_cases hk : k = i
    · subst hk; simp
    · simp only [hk, dite_false]
      have hne : (g.symm ⟨k, hk⟩).val ≠ i := (g.symm ⟨k, hk⟩).property
      simp [hne]

/-- Restrict a permutation of `I` fixing `i` to `{k : I // k ≠ i}`. -/
def restrictPerm (i : I) (g : Perm I) (hg : g i = i) : Perm {k : I // k ≠ i} where
  toFun x := ⟨g x.val, fun h => x.property (g.injective (h.trans hg.symm))⟩
  invFun x := ⟨g.symm x.val, fun h => x.property (by
    have h1 := congrArg g h
    simpa [hg] using h1)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv x := Subtype.ext (g.apply_symm_apply x.val)

omit [Fintype I] in
theorem extendPerm_self (i : I) (g : Perm {k : I // k ≠ i}) : extendPerm i g i = i := by
  simp [extendPerm]

omit [Fintype I] in
theorem extendPerm_ne (i : I) (g : Perm {k : I // k ≠ i}) (x : {k : I // k ≠ i}) :
    extendPerm i g x.val = (g x).val := by
  simp [extendPerm, x.property]

omit [Fintype I] in
theorem extendPerm_inj (i : I) : Function.Injective (extendPerm i) := by
  intro g₁ g₂ h
  ext x
  have hx := congrArg (fun p : Perm I => p x.val) h
  simpa [extendPerm_ne] using hx

omit [Fintype I] in
theorem extendPerm_restrict (i : I) (g : Perm I) (hg : g i = i) :
    extendPerm i (restrictPerm i g hg) = g := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [extendPerm_self, hg]
  · simp [extendPerm, restrictPerm, hk]

theorem cofactor_symm {V : Matrix I I ℝ} (hs : V.IsSymm) (a b : I) :
    Minors.cofactor V a b = Minors.cofactor V b a := by
  unfold Minors.cofactor
  rw [← Equiv.sum_comp (Equiv.inv (Perm I))]
  refine Finset.sum_congr rfl fun g _ => ?_
  change (if g.symm a = b then Minors.mass V a g.symm else 0) =
    if g b = a then Minors.mass V b g else 0
  have hiff : g.symm a = b ↔ g b = a := ⟨fun h => by rw [← h, g.apply_symm_apply],
    fun h => by rw [← h, g.symm_apply_apply]⟩
  by_cases h : g b = a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, Minors.mass, Minors.mass]
    symm
    refine Finset.prod_bij (fun r _ => g r)
      (fun r hr => Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hr).1
        (g.injective (e.trans h.symm)), Finset.mem_univ _⟩)
      (fun _ _ _ _ e => g.injective e)
      (fun r hr => ⟨g.symm r, Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hr).1
        (by rw [← g.apply_symm_apply r, e, h]), Finset.mem_univ _⟩, g.apply_symm_apply r⟩)
      (fun r _ => by rw [g.symm_apply_apply, hs.apply (g r) r])
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

theorem cofactor_le_resolvent {C : Matrix I I ℝ}
    (hn : ∀ i j, 0 ≤ C i j) (hd : ∀ i, C i i = 0) (hC : ‖C‖ < 1) (k l : I) :
    Minors.cofactor (1 + C) k l ≤ resolvent C 1 l k * Minors.cofactor (1 + C) k k := by
  let v : I → ℝ := fun r => Minors.cofactor (1 + C) k r
  let b : I → ℝ := fun r => if r = k then Minors.cofactor (1 + C) k k else 0
  have hv_nn : ∀ r, 0 ≤ v r := fun r => Minors.nonneg (Minors.nonnegative hn) k r
  have hstep (r : I) : v r ≤ (C *ᵥ v) r + b r := by
    by_cases hr : r = k
    · subst hr
      have hcv : 0 ≤ (C *ᵥ v) r :=
        Finset.sum_nonneg fun s _ => mul_nonneg (hn r s) (hv_nn s)
      dsimp only [v, b]
      rw [ite_eq_left rfl]
      linarith
    · dsimp only [v, b]
      rw [ite_eq_right hr, add_zero]
      exact Minors.step hn hd (Ne.symm hr)
  have hle := resolvent_mul_le hn hC hstep l
  refine hle.trans_eq ?_
  rw [mulVec, dotProduct, Finset.sum_eq_single k]
  · simp [b]
  · intro r _ hr; simp [b, hr]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem cofactor_diag_le_perm {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) (k : I) :
    Minors.cofactor (1 + C) k k ≤ (1 + C).permanent := by
  rw [Minors.expansion C k]
  have hnn : 0 ≤ ∑ j, C k j * Minors.cofactor (1 + C) k j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (hn k j) (Minors.nonneg (Minors.nonnegative hn) k j)
  linarith

theorem cofactor_le_resolvent_perm {C : Matrix I I ℝ}
    (hn : ∀ i j, 0 ≤ C i j) (hd : ∀ i, C i i = 0) (hC : ‖C‖ < 1) (k l : I) :
    Minors.cofactor (1 + C) k l ≤ resolvent C 1 l k * (1 + C).permanent :=
  (cofactor_le_resolvent hn hd hC k l).trans
    (mul_le_mul_of_nonneg_left (cofactor_diag_le_perm hn k) (resolvent_nonneg hn hC l k))

theorem cofactor_diag_eq_sub (V : Matrix I I ℝ) (i : I) :
    Minors.cofactor V i i =
      (V.submatrix (Subtype.val : {k : I // k ≠ i} → I) Subtype.val).permanent := by
  rw [Minors.cofactor, ← Finset.sum_filter, perm_rows]
  symm
  refine Finset.sum_bij (fun g _ => extendPerm i g)
    (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendPerm_self i g⟩)
    (fun _ _ _ _ h => extendPerm_inj i h)
    (fun g hg => ⟨restrictPerm i g (Finset.mem_filter.mp hg).2, Finset.mem_univ _,
      extendPerm_restrict i g (Finset.mem_filter.mp hg).2⟩)
    (fun g _ => ?_)
  rw [Minors.mass]
  refine Finset.prod_bij (fun r _ => r.val)
    (fun r _ => Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun r hr => ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
    (fun r _ => ?_)
  rw [extendPerm_ne]; rfl

theorem cofactor_off_eq_sum (V : Matrix I I ℝ) (i : I) (j : {k : I // k ≠ i}) :
    let C := V.submatrix (Subtype.val : {k : I // k ≠ i} → I) Subtype.val
    Minors.cofactor V i j.val = ∑ k : {k : I // k ≠ i}, V k.val i * Minors.cofactor C k j := by
  intro C
  let J := {k : I // k ≠ i}
  have h1 : Minors.cofactor V i j.val =
      ∑ k : J, ∑ g : Perm I, if g i = j.val ∧ g k.val = i then Minors.mass V i g else 0 := by
    rw [Minors.cofactor, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hgi : g i = j.val
    · have hne : g.symm i ≠ i := fun h => by
        have := congrArg g h
        rw [g.apply_symm_apply] at this
        exact j.property (hgi.symm.trans this.symm)
      let k0 : J := ⟨g.symm i, hne⟩
      rw [ite_eq_left hgi, Finset.sum_eq_single k0]
      · have hk0 : g k0.val = i := g.apply_symm_apply i
        simp [hgi, hk0]
      · intro k _ hk
        have hnk : g k.val ≠ i := fun h => hk (Subtype.ext (by
          have := congrArg g.symm h; simpa [k0] using this))
        simp [hnk]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · simp [hgi]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Minors.cofactor, Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun g' _ => extendPerm i g' * Equiv.swap i k.val)
    (fun g' hg' => by
      have hgk : g' k = j := (Finset.mem_filter.mp hg').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [Perm.mul_apply, Equiv.swap_apply_left, extendPerm_ne, hgk]
      · rw [Perm.mul_apply, Equiv.swap_apply_right, extendPerm_self])
    (fun g₁ _ g₂ _ h => extendPerm_inj i (mul_right_cancel h))
    (fun g hg => by
      obtain ⟨hgi, hgk⟩ := (Finset.mem_filter.mp hg).2
      have hfix : (g * Equiv.swap i k.val) i = i := by
        rw [Perm.mul_apply, Equiv.swap_apply_left, hgk]
      refine ⟨restrictPerm i (g * Equiv.swap i k.val) hfix, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · apply Subtype.ext
        change (g * Equiv.swap i k.val) k.val = j.val
        rw [Perm.mul_apply, Equiv.swap_apply_right, hgi]
      · rw [extendPerm_restrict, mul_assoc, Equiv.swap_mul_self, mul_one])
    (fun g' _ => ?_)
  rw [Minors.mass, Minors.mass]
  have hk_mem : k.val ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hk_mem]
  have hval_k : V k.val ((extendPerm i g' * Equiv.swap i k.val) k.val) = V k.val i := by
    rw [Perm.mul_apply, Equiv.swap_apply_right, extendPerm_self]
  rw [hval_k]
  congr 1
  refine Finset.prod_bij (fun r _ => r.val)
    (fun r hr => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (Subtype.ext h),
      Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun r hr => by
      have hne_k : r ≠ k.val := (Finset.mem_erase.mp hr).1
      have hne_i : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      exact ⟨⟨r, hne_i⟩, Finset.mem_erase.mpr ⟨fun h => hne_k (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
    (fun r hr => by
      have hne_k : r.val ≠ k.val := fun h => (Finset.mem_erase.mp hr).1 (Subtype.ext h)
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne r.property hne_k, extendPerm_ne]
      rfl)

theorem Z_add_one {N : Matrix I I ℝ} (hs : N.IsSymm) (hd : ∀ k, N k k = 0) (i : I) :
    let J := {k : I // k ≠ i}
    let C : Matrix J J ℝ := N.submatrix Subtype.val Subtype.val
    let w : J → ℝ := fun k => N i k.val
    (1 + N).permanent =
      (1 + C).permanent + ∑ k : J, ∑ l : J, w k * Minors.cofactor (1 + C) k l * w l := by
  intro J C w
  have hsub : (1 + N).submatrix (Subtype.val : J → I) Subtype.val = 1 + C := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [C]
    · have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      simp [C, hab, hval]
  rw [Minors.expansion N i, cofactor_diag_eq_sub, hsub]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd i, zero_mul, zero_add]
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun k => k ≠ i)
    (fun k => by simp [Finset.mem_erase])]
  have hterm (l : J) : N i l.val * Minors.cofactor (1 + N) i l.val =
      ∑ k : J, w k * Minors.cofactor (1 + C) k l * w l := by
    rw [cofactor_off_eq_sum (1 + N) i l, hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (1 + N) k.val i = w k := by
      rw [Matrix.add_apply, Matrix.one_apply, ite_eq_right k.property, zero_add, ← hs.apply k.val i]
    rw [hk]; dsimp only [w]; ring
  simp_rw [hterm]
  exact Finset.sum_comm

/-- Two-deleted permanent minor summing over permutations sending `a ↦ b` and `r ↦ c`. -/
def minor2 (V : Matrix I I ℝ) (a r b c : I) : ℝ :=
  ∑ g : Perm I, if g a = b ∧ g r = c then
    ∏ x ∈ (Finset.univ.erase a).erase r, V x (g x) else 0

theorem minor2_nonneg {V : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ V i j) (a r b c : I) :
    0 ≤ minor2 V a r b c :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (Finset.prod_nonneg fun _ _ => hn _ _) le_rfl

theorem minor2_le_resolvent {C : Matrix I I ℝ} (hs : C.IsSymm)
    (hn : ∀ i j, 0 ≤ C i j) (hd : ∀ i, C i i = 0) (hC : ‖C‖ < 1)
    {a r : I} (har : a ≠ r) (b c : I) :
    minor2 (1 + C) a r b c ≤
      (resolvent C 1 a b * resolvent C 1 r c + resolvent C 1 a c * resolvent C 1 r b) *
        (1 + C).permanent := by
  let v : I → ℝ := fun x => minor2 (1 + C) a r b x
  let rhs : I → ℝ := fun x =>
    (if x = r then Minors.cofactor (1 + C) a b else 0) +
    (if x = a then Minors.cofactor (1 + C) r b else 0)
  have hstep (x : I) : v x ≤ (C *ᵥ v) x + rhs x := by
    by_cases hxr : x = r
    · subst hxr
      have hcv : 0 ≤ (C *ᵥ v) x :=
        Finset.sum_nonneg fun s _ => mul_nonneg (hn x s) (minor2_nonneg (Minors.nonnegative hn) _ _ _ _)
      have hvr : v x ≤ Minors.cofactor (1 + C) a b := by
        dsimp only [v, minor2]
        rw [Minors.cofactor]
        refine Finset.sum_le_sum fun g _ => ?_
        split_ifs with h1 h2
        · obtain ⟨_, hgx⟩ := h1
          have hx_mem : x ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ _⟩
          rw [Minors.mass, ← Finset.mul_prod_erase _ _ hx_mem, hgx, Minors.unit hd, one_mul]
        · exact absurd h1.1 h2
        · exact Finset.prod_nonneg fun _ _ => Minors.nonnegative hn _ _
        · exact le_rfl
      dsimp only [rhs]
      rw [ite_eq_left rfl, ite_eq_right har.symm, add_zero]
      linarith
    by_cases hxa : x = a
    · subst hxa
      have hcv : 0 ≤ (C *ᵥ v) x :=
        Finset.sum_nonneg fun s _ => mul_nonneg (hn x s) (minor2_nonneg (Minors.nonnegative hn) _ _ _ _)
      have hva : v x ≤ Minors.cofactor (1 + C) r b := by
        dsimp only [v, minor2]
        rw [Minors.cofactor, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap r x))
          (fun g : Perm I => if g r = b then Minors.mass (1 + C) r g else 0)]
        refine Finset.sum_le_sum fun g _ => ?_
        change (if g x = b ∧ g r = x then _ else 0) ≤
          if (g * Equiv.swap r x) r = b then Minors.mass (1 + C) r (g * Equiv.swap r x) else 0
        split_ifs with h1 h2
        · obtain ⟨_, hgr⟩ := h1
          have hx_mem : x ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨har, Finset.mem_univ _⟩
          rw [Minors.mass, ← Finset.mul_prod_erase _ _ hx_mem, Perm.mul_apply,
            Equiv.swap_apply_right, hgr, Minors.unit hd, one_mul, Finset.erase_right_comm]
          refine le_of_eq (Finset.prod_congr rfl fun t ht => ?_)
          have ht1 : t ≠ x := (Finset.mem_erase.mp ht).1
          have ht2 : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ht2 ht1]
        · exfalso; apply h2
          rw [Perm.mul_apply, Equiv.swap_apply_left]; exact h1.1
        · exact Finset.prod_nonneg fun _ _ => Minors.nonnegative hn _ _
        · exact le_rfl
      dsimp only [rhs]
      rw [ite_eq_right har, zero_add, ite_eq_left rfl]
      linarith
    · have hrhs : rhs x = 0 := by dsimp only [rhs]; rw [ite_eq_right hxr, ite_eq_right hxa, add_zero]
      rw [hrhs, add_zero]
      have hsplit : (C *ᵥ v) x =
          ∑ g : Perm I, if g a = b then
            C x (g r) * ∏ t ∈ (Finset.univ.erase a).erase r, (1 + C) t (g t) else 0 := by
        rw [mulVec, dotProduct]
        dsimp only [v, minor2]
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hga : g a = b
        · rw [ite_eq_left hga, Finset.sum_eq_single (g r)]
          · simp [hga]
          · intro s _ hs'; simp [Ne.symm hs']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hga]
      rw [hsplit, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap r x))
        (fun g : Perm I => if g a = b then
          C x (g r) * ∏ t ∈ (Finset.univ.erase a).erase r, (1 + C) t (g t) else 0)]
      dsimp only [v, minor2]
      refine Finset.sum_le_sum fun g _ => ?_
      change (if g a = b ∧ g r = x then _ else 0) ≤
        if (g * Equiv.swap r x) a = b then
          C x ((g * Equiv.swap r x) r) *
            ∏ t ∈ (Finset.univ.erase a).erase r, (1 + C) t ((g * Equiv.swap r x) t) else 0
      split_ifs with h1 h2
      · obtain ⟨_, hgr⟩ := h1
        have hne : x ≠ g x := fun e => hxr (g.injective (hgr.trans e)).symm
        have hx_mem : x ∈ (Finset.univ.erase a).erase r :=
          Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩⟩
        rw [← Finset.mul_prod_erase _ _ hx_mem,
          ← Finset.mul_prod_erase _ (fun t => (1 + C) t ((g * Equiv.swap r x) t)) hx_mem,
          Perm.mul_apply, Equiv.swap_apply_left,
          Perm.mul_apply, Equiv.swap_apply_right, hgr, Minors.unit hd, one_mul]
        have hCx : (1 + C) x (g x) = C x (g x) := by
          rw [Matrix.add_apply, Matrix.one_apply, ite_eq_right hne, zero_add]
        rw [hCx]
        refine le_of_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun t ht => ?_))
        have ht1 : t ≠ x := (Finset.mem_erase.mp ht).1
        have ht2 : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ht2 ht1]
      · exfalso; apply h2
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne har (Ne.symm hxa)]; exact h1.1
      · exact mul_nonneg (hn _ _) (Finset.prod_nonneg fun _ _ => Minors.nonnegative hn _ _)
      · exact le_rfl
  have hle := resolvent_mul_le hn hC hstep c
  have hrhs_eval : (resolvent C 1 *ᵥ rhs) c =
      resolvent C 1 c r * Minors.cofactor (1 + C) a b +
      resolvent C 1 c a * Minors.cofactor (1 + C) r b := by
    rw [mulVec, dotProduct]
    simp_rw [rhs, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hrhs_eval] at hle
  have hGsym : (resolvent C 1).IsSymm := resolvent_symm hs hC
  have h1 := cofactor_le_resolvent_perm hn hd hC a b
  have h2 := cofactor_le_resolvent_perm hn hd hC r b
  have hnn1 : 0 ≤ resolvent C 1 c r := resolvent_nonneg hn hC c r
  have hnn2 : 0 ≤ resolvent C 1 c a := resolvent_nonneg hn hC c a
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hnn1) (mul_le_mul_of_nonneg_left h2 hnn2)
  refine (hle.trans h3).trans_eq ?_
  rw [← hGsym.apply c r, ← hGsym.apply b a, ← hGsym.apply c a, ← hGsym.apply b r]
  ring

theorem cofactor_add_one {V : Matrix I I ℝ} {i : I} (hii : V i i = 1)
    (a b : {k : I // k ≠ i}) :
    let J := {k : I // k ≠ i}
    let C : Matrix J J ℝ := V.submatrix Subtype.val Subtype.val
    Minors.cofactor V a.val b.val =
      Minors.cofactor C a b +
      ∑ r ∈ Finset.univ.erase a, ∑ c : J, V r.val i * V i c.val * minor2 C a r b c := by
  intro J C
  have hsplit : Minors.cofactor V a.val b.val =
      (∑ g : Perm I, if g a.val = b.val ∧ g i = i then Minors.mass V a.val g else 0) +
      (∑ g : Perm I, if g a.val = b.val ∧ g i ≠ i then Minors.mass V a.val g else 0) := by
    rw [Minors.cofactor, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h1 : g a.val = b.val <;> by_cases h2 : g i = i <;> simp [h1, h2]
  rw [hsplit]
  congr 1
  · rw [Minors.cofactor, ← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun g' _ => extendPerm i g')
      (fun g' hg' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [extendPerm_ne, (Finset.mem_filter.mp hg').2], extendPerm_self i g'⟩)
      (fun _ _ _ _ h => extendPerm_inj i h)
      (fun g hg => by
        obtain ⟨hga, hgi⟩ := (Finset.mem_filter.mp hg).2
        refine ⟨restrictPerm i g hgi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          extendPerm_restrict i g hgi⟩
        apply Subtype.ext; exact hga)
      (fun g' _ => ?_)
    rw [Minors.mass, Minors.mass]
    have hi_mem : i ∈ Finset.univ.erase a.val := Finset.mem_erase.mpr ⟨a.property.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hi_mem, extendPerm_self, hii, one_mul]
    refine Finset.prod_bij (fun r _ => r.val)
      (fun r hr => Finset.mem_erase.mpr ⟨r.property,
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (Subtype.ext h), Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun r hr => by
        have hne_i : r ≠ i := (Finset.mem_erase.mp hr).1
        have hne_a : r ≠ a.val := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        exact ⟨⟨r, hne_i⟩, Finset.mem_erase.mpr ⟨fun h => hne_a (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun r _ => by rw [extendPerm_ne]; rfl)
  · have hpart2 :
        (∑ g : Perm I, if g a.val = b.val ∧ g i ≠ i then Minors.mass V a.val g else 0) =
        ∑ r ∈ Finset.univ.erase a, ∑ c : J,
          ∑ g : Perm I, if g a.val = b.val ∧ g r.val = i ∧ g i = c.val then
            Minors.mass V a.val g else 0 := by
      have hcomm :
          ∑ r ∈ Finset.univ.erase a, ∑ c : J,
            ∑ g : Perm I, (if g a.val = b.val ∧ g r.val = i ∧ g i = c.val then Minors.mass V a.val g else 0) =
          ∑ g : Perm I, ∑ r ∈ Finset.univ.erase a, ∑ c : J,
            (if g a.val = b.val ∧ g r.val = i ∧ g i = c.val then Minors.mass V a.val g else 0) := by
        calc _ = ∑ r ∈ Finset.univ.erase a, ∑ g : Perm I, ∑ c : J,
              (if g a.val = b.val ∧ g r.val = i ∧ g i = c.val then Minors.mass V a.val g else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : g a.val = b.val ∧ g i ≠ i
      · obtain ⟨hga, hgi⟩ := h
        have hr_ne_i : g.symm i ≠ i := fun e => by
          have := congrArg g e; rw [g.apply_symm_apply] at this; exact hgi this.symm
        let r0 : J := ⟨g.symm i, hr_ne_i⟩
        have hr0_mem : r0 ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨fun e => by
          have h1 : g a.val = i := by
            have := congrArg Subtype.val e
            have := congrArg g this.symm
            simpa [r0] using this
          exact b.property (hga.symm.trans h1), Finset.mem_univ _⟩
        let c0 : J := ⟨g i, hgi⟩
        rw [ite_eq_left ⟨hga, hgi⟩, Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single c0]
          · have hr0 : g r0.val = i := g.apply_symm_apply i
            simp [hga, hr0, c0]
          · intro c _ hc
            have hnc : g i ≠ c.val := fun e => hc (Subtype.ext e.symm)
            simp [hnc]
          · intro hm; exact absurd (Finset.mem_univ c0) hm
        · intro r _ hr
          refine Finset.sum_eq_zero fun c _ => ?_
          have hnr : g r.val ≠ i := fun e => hr (Subtype.ext (by
            have := congrArg g.symm e; simpa [r0] using this))
          simp [hnr]
        · intro hm; exact absurd hr0_mem hm
      · rw [ite_eq_right h]
        symm
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
        have hfalse : ¬ (g a.val = b.val ∧ g r.val = i ∧ g i = c.val) := by
          rintro ⟨h1, _, h3⟩
          exact h ⟨h1, h3 ▸ c.property⟩
        simp [hfalse]
    rw [hpart2]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun c _ => ?_
    have hra : r ≠ a := (Finset.mem_erase.mp hr).1
    have hra_val : r.val ≠ a.val := fun h => hra (Subtype.ext h)
    rw [minor2, Finset.mul_sum]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun g' _ => extendPerm i g' * Equiv.swap i r.val)
      (fun g' hg' => by
        obtain ⟨hga, hgr⟩ := (Finset.mem_filter.mp hg').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a.property hra_val.symm, extendPerm_ne, hga]
        · rw [Perm.mul_apply, Equiv.swap_apply_right, extendPerm_self]
        · rw [Perm.mul_apply, Equiv.swap_apply_left, extendPerm_ne, hgr])
      (fun g₁ _ g₂ _ h => extendPerm_inj i (mul_right_cancel h))
      (fun g hg => by
        obtain ⟨hga, hgr, hgi⟩ := (Finset.mem_filter.mp hg).2
        have hfix : (g * Equiv.swap i r.val) i = i := by
          rw [Perm.mul_apply, Equiv.swap_apply_left, hgr]
        refine ⟨restrictPerm i (g * Equiv.swap i r.val) hfix,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · apply Subtype.ext
          change (g * Equiv.swap i r.val) a.val = b.val
          rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne a.property hra_val.symm, hga]
        · apply Subtype.ext
          change (g * Equiv.swap i r.val) r.val = c.val
          rw [Perm.mul_apply, Equiv.swap_apply_right, hgi]
        · rw [extendPerm_restrict, mul_assoc, Equiv.swap_mul_self, mul_one])
      (fun g' hg' => ?_)
    obtain ⟨_, hgr⟩ := (Finset.mem_filter.mp hg').2
    rw [Minors.mass]
    have hi_mem : i ∈ Finset.univ.erase a.val := Finset.mem_erase.mpr ⟨a.property.symm, Finset.mem_univ _⟩
    have hr_mem : r.val ∈ (Finset.univ.erase a.val).erase i :=
      Finset.mem_erase.mpr ⟨r.property, Finset.mem_erase.mpr ⟨hra_val, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hr_mem]
    have hvi : V i ((extendPerm i g' * Equiv.swap i r.val) i) = V i c.val := by
      rw [Perm.mul_apply, Equiv.swap_apply_left, extendPerm_ne, hgr]
    have hvr : V r.val ((extendPerm i g' * Equiv.swap i r.val) r.val) = V r.val i := by
      rw [Perm.mul_apply, Equiv.swap_apply_right, extendPerm_self]
    rw [hvi, hvr, ← mul_assoc, mul_comm (V i c.val) (V r.val i)]
    congr 1
    refine Finset.prod_bij (fun x _ => x.val)
      (fun x hx => by
        have hx1 : x.val ≠ r.val := fun e => (Finset.mem_erase.mp hx).1 (Subtype.ext e)
        have hx2 : x.val ≠ a.val := fun e =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Subtype.ext e)
        exact Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨x.property,
          Finset.mem_erase.mpr ⟨hx2, Finset.mem_univ _⟩⟩⟩)
      (fun _ _ _ _ e => Subtype.ext e)
      (fun x hx => by
        have hx1 : x ≠ r.val := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hx3 : x ≠ a.val := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
        refine ⟨⟨x, hx2⟩, Finset.mem_erase.mpr ⟨fun e => hx1 (congrArg Subtype.val e),
          Finset.mem_erase.mpr ⟨fun e => hx3 (congrArg Subtype.val e), Finset.mem_univ _⟩⟩, rfl⟩)
      (fun x hx => by
        have hx1 : x.val ≠ r.val := fun e => (Finset.mem_erase.mp hx).1 (Subtype.ext e)
        rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.property hx1, extendPerm_ne]
        rfl)

theorem permanent_submatrix_equiv {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix I I ℝ) (e : J ≃ I) :
    (M.submatrix e e).permanent = M.permanent := by
  rw [perm_rows, perm_rows]
  refine Finset.sum_bij (fun g _ => e.permCongr g) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e.permCongr.injective h)
    (fun g _ => ⟨e.symm.permCongr g, Finset.mem_univ _, by ext x; simp⟩)
    (fun g _ => ?_)
  refine Finset.prod_bij (fun r _ => e r) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e.injective h)
    (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
    (fun r _ => by simp)

theorem resolvent_submatrix_equiv {J : Type} [Fintype J] [DecidableEq J]
    {C : Matrix I I ℝ} (hC : ‖C‖ < 1) (e : J ≃ I) :
    resolvent (C.submatrix e e) 1 = (resolvent C 1).submatrix e e := by
  have h1 : (1 - C.submatrix e e) * (resolvent C 1).submatrix e e = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    have hsum : ∑ k : J, (1 - C.submatrix e e) a k * (resolvent C 1).submatrix e e k b =
        ∑ r : I, (1 - C) (e a) r * resolvent C 1 r (e b) := by
      refine Finset.sum_bij (fun k _ => e k) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e.injective h)
        (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
        (fun k _ => ?_)
      simp [Matrix.sub_apply, Matrix.one_apply, e.injective.eq_iff]
    rw [hsum, ← Matrix.mul_apply]
    have hm := mul_resolvent hC
    rw [one_smul] at hm
    rw [hm]
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hnorm : ‖C.submatrix e e‖ < 1 := by
    have hle : ‖C.submatrix e e‖ ≤ ‖C‖ := by
      -- Even simpler: direct unit check! Wait: let's prove ‖C.submatrix e e‖ ≤ ‖C‖ directly via opNorm
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun v => ?_
      let w : I → ℝ := fun r => v.ofLp (e.symm r)
      have hnw : ‖WithLp.toLp 2 w‖ = ‖v‖ := by
        have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          symm
          refine Finset.sum_bij (fun k _ => e k) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
            (fun k _ => by simp [w])
        nlinarith [norm_nonneg (WithLp.toLp 2 w), norm_nonneg v]
      have hmv : ‖WithLp.toLp 2 ((C.submatrix e e) *ᵥ v.ofLp)‖ = ‖WithLp.toLp 2 (C *ᵥ w)‖ := by
        have hsq : ‖WithLp.toLp 2 ((C.submatrix e e) *ᵥ v.ofLp)‖ ^ 2 = ‖WithLp.toLp 2 (C *ᵥ w)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_bij (fun k _ => e k) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
            (fun k _ => ?_)
          simp only [Real.norm_eq_abs, sq_abs]
          congr 1
          rw [mulVec, dotProduct, mulVec, dotProduct]
          refine Finset.sum_bij (fun l _ => e l) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
            (fun l _ => by simp [w])
        nlinarith [norm_nonneg (WithLp.toLp 2 ((C.submatrix e e) *ᵥ v.ofLp)),
          norm_nonneg (WithLp.toLp 2 (C *ᵥ w))]
      change ‖WithLp.toLp 2 ((C.submatrix e e) *ᵥ v.ofLp)‖ ≤ ‖C‖ * ‖v‖
      rw [hmv, ← hnw]
      exact C.l2_opNorm_mulVec w
    exact hle.trans_lt hC
  have hleft := resolvent_mul hnorm
  rw [one_smul] at hleft
  calc resolvent (C.submatrix e e) 1
      = resolvent (C.submatrix e e) 1 * 1 := (Matrix.mul_one _).symm
    _ = resolvent (C.submatrix e e) 1 * ((1 - C.submatrix e e) * (resolvent C 1).submatrix e e) := by
        rw [h1]
    _ = (resolvent (C.submatrix e e) 1 * (1 - C.submatrix e e)) * (resolvent C 1).submatrix e e :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (resolvent C 1).submatrix e e := by rw [hleft, Matrix.one_mul]

/-- Two-vertex deletion bound:
`(1 + N).permanent ≤ ((1 + a)(1 + b) + (t + f)^2) * (1 + C).permanent`. -/
theorem Z_add_two {N : Matrix I I ℝ} (hs : N.IsSymm) (hn : ∀ i j, 0 ≤ N i j)
    (hd : ∀ i, N i i = 0) (hN : ‖N‖ < 1) {i j : I} (hij : i ≠ j) :
    let J := {k : I // k ≠ i ∧ k ≠ j}
    let C : Matrix J J ℝ := N.submatrix Subtype.val Subtype.val
    let u : J → ℝ := fun k => N i k.val
    let w : J → ℝ := fun k => N j k.val
    let G : Matrix J J ℝ := resolvent C 1
    let a := u ⬝ᵥ (G *ᵥ u)
    let b := w ⬝ᵥ (G *ᵥ w)
    let f := u ⬝ᵥ (G *ᵥ w)
    (1 + N).permanent ≤ ((1 + a) * (1 + b) + (N i j + f) ^ 2) * (1 + C).permanent := by
  intro J C u w G a b f
  let J1 := {k : I // k ≠ i}
  let j1 : J1 := ⟨j, hij.symm⟩
  let N1 : Matrix J1 J1 ℝ := N.submatrix Subtype.val Subtype.val
  let w1 : J1 → ℝ := fun k => N i k.val
  let J2 := {k : J1 // k ≠ j1}
  let C2 : Matrix J2 J2 ℝ := N1.submatrix Subtype.val Subtype.val
  let u2 : J2 → ℝ := fun k => N i k.val.val
  let w2 : J2 → ℝ := fun k => N j k.val.val
  let e : J2 ≃ J :=
    { toFun := fun k => ⟨k.val.val, ⟨k.val.property, fun h => k.property (Subtype.ext h)⟩⟩
      invFun := fun k => ⟨⟨k.val, k.property.1⟩, fun h => k.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hC2_eq : C2 = C.submatrix e e := rfl
  have hN1_sym : N1.IsSymm := hs.submatrix Subtype.val
  have hN1_nn : ∀ x y, 0 ≤ N1 x y := fun x y => hn x.val y.val
  have hN1_diag : ∀ x, N1 x x = 0 := fun x => hd x.val
  have hC2_sym : C2.IsSymm := hN1_sym.submatrix Subtype.val
  have hC2_nn : ∀ x y, 0 ≤ C2 x y := fun x y => hn x.val.val y.val.val
  have hC2_diag : ∀ x, C2 x x = 0 := fun x => hd x.val.val
  have hC_norm : ‖C‖ < 1 := (submatrix_norm_le hs hn Subtype.val_injective).trans_lt hN
  have hC2_norm : ‖C2‖ < 1 := by
    have hinj : Function.Injective (fun k : J2 => k.val.val) := fun x y h =>
      Subtype.ext (Subtype.ext h)
    exact (submatrix_norm_le hs hn hinj).trans_lt hN
  let G2 : Matrix J2 J2 ℝ := resolvent C2 1
  have hG2_sym : G2.IsSymm := resolvent_symm hC2_sym hC2_norm
  have hG2_nn : ∀ x y, 0 ≤ G2 x y := fun x y => resolvent_nonneg hC2_nn hC2_norm x y
  have hG2_eq : G2 = G.submatrix e e := resolvent_submatrix_equiv hC_norm e
  have hperm_eq : (1 + C2).permanent = (1 + C).permanent := by
    have hsub : (1 + C).submatrix e e = 1 + C2 := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [C2, C, N1, e]
      · have hval : x.val.val ≠ y.val.val := fun h => hxy (Subtype.ext (Subtype.ext h))
        simp [C2, C, N1, e, hxy, hval]
    rw [← hsub, permanent_submatrix_equiv]
  have hquad_eq (v1 v2 : J → ℝ) :
      (fun k : J2 => v1 (e k)) ⬝ᵥ (G2 *ᵥ (fun k : J2 => v2 (e k))) = v1 ⬝ᵥ (G *ᵥ v2) := by
    rw [dotProduct, dotProduct]
    refine Finset.sum_bij (fun k _ => e k) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
      (fun k _ => ?_)
    congr 1
    rw [mulVec, dotProduct, mulVec, dotProduct]
    refine Finset.sum_bij (fun l _ => e l) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun r _ => ⟨e.symm r, Finset.mem_univ _, e.apply_symm_apply r⟩)
      (fun l _ => by rw [hG2_eq]; rfl)
  have ha_eq : u2 ⬝ᵥ (G2 *ᵥ u2) = a := hquad_eq u u
  have hb_eq : w2 ⬝ᵥ (G2 *ᵥ w2) = b := hquad_eq w w
  have hf_eq : u2 ⬝ᵥ (G2 *ᵥ w2) = f := hquad_eq u w
  have hperm_nn : 0 ≤ (1 + C2).permanent := by
    rw [perm_rows]
    exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Minors.nonnegative hC2_nn _ _
  have hsub1 : (1 + N1).submatrix (Subtype.val : J2 → J1) Subtype.val = 1 + C2 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [C2]
    · have hv : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      simp [C2, hxy, hv]
  -- Expand (1 + N).permanent at i
  rw [Z_add_one hs hd i]
  change (1 + N1).permanent + ∑ x : J1, ∑ y : J1, w1 x * Minors.cofactor (1 + N1) x y * w1 y ≤ _
  -- Part 1: (1 + N1).permanent ≤ (1 + b) * (1 + C2).permanent
  have hpart1 : (1 + N1).permanent ≤ (1 + b) * (1 + C2).permanent := by
    rw [Z_add_one hN1_sym hN1_diag j1]
    have hsum : ∑ k : J2, ∑ l : J2, w2 k * Minors.cofactor (1 + C2) k l * w2 l ≤
        (w2 ⬝ᵥ (G2 *ᵥ w2)) * (1 + C2).permanent := by
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      have hc := cofactor_le_resolvent_perm hC2_nn hC2_diag hC2_norm k l
      change Minors.cofactor (1 + C2) k l ≤ G2 l k * (1 + C2).permanent at hc
      rw [← hG2_sym.apply l k] at hc
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (hn j k.val.val)) (hn j l.val.val)
      refine hmul.trans_eq ?_; dsimp only [w2]; ring
    change (1 + C2).permanent + ∑ k : J2, ∑ l : J2, w2 k * Minors.cofactor (1 + C2) k l * w2 l ≤ _
    rw [hb_eq] at hsum
    linarith
  -- Split the J1 × J1 double sum at j1
  have hsplit1 (g : J1 → ℝ) : ∑ x : J1, g x = g j1 + ∑ x : J2, g x.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase j1) (p := fun k => k ≠ j1)
      (fun k => by simp [Finset.mem_erase]) g
  have hdouble :
      ∑ x : J1, ∑ y : J1, w1 x * Minors.cofactor (1 + N1) x y * w1 y =
      w1 j1 * Minors.cofactor (1 + N1) j1 j1 * w1 j1 +
      ∑ y : J2, w1 j1 * Minors.cofactor (1 + N1) j1 y.val * w1 y.val +
      ∑ x : J2, w1 x.val * Minors.cofactor (1 + N1) x.val j1 * w1 j1 +
      ∑ x : J2, ∑ y : J2, w1 x.val * Minors.cofactor (1 + N1) x.val y.val * w1 y.val := by
    rw [hsplit1]
    simp_rw [hsplit1, Finset.sum_add_distrib]
    ring
  rw [hdouble]
  -- Part 2: (j1, j1) term = (N i j)^2 * (1 + C2).permanent
  have hpart2 : w1 j1 * Minors.cofactor (1 + N1) j1 j1 * w1 j1 =
      N i j ^ 2 * (1 + C2).permanent := by
    rw [cofactor_diag_eq_sub, hsub1]
    dsimp only [w1, j1]; ring
  -- Part 3: (j1, y) and (x, j1) cross sums
  have hcross_one : ∑ y : J2, w1 j1 * Minors.cofactor (1 + N1) j1 y.val * w1 y.val ≤
      N i j * f * (1 + C2).permanent := by
    have hterm (y : J2) : w1 j1 * Minors.cofactor (1 + N1) j1 y.val * w1 y.val ≤
        N i j * (u2 y * (G2 *ᵥ w2) y) * (1 + C2).permanent := by
      rw [cofactor_off_eq_sum (1 + N1) j1 y, hsub1]
      have hsum : ∑ k : J2, (1 + N1) k.val j1 * Minors.cofactor (1 + C2) k y ≤
          (G2 *ᵥ w2) y * (1 + C2).permanent := by
        rw [mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (1 + N1) k.val j1 = w2 k := by
          rw [Matrix.add_apply, Matrix.one_apply, ite_eq_right k.property, zero_add]
          exact (hs.apply k.val.val j).symm
        rw [h1]
        have hc := cofactor_le_resolvent_perm hC2_nn hC2_diag hC2_norm k y
        have hmul := mul_le_mul_of_nonneg_left hc (hn j k.val.val)
        refine hmul.trans_eq ?_; ring
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (hn i j)) (hn i y.val.val)
      refine hmul.trans_eq ?_; dsimp only [w1, j1, u2]; ring
    refine (Finset.sum_le_sum fun y _ => hterm y).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← hf_eq]
    rfl
  have hcross_two : ∑ x : J2, w1 x.val * Minors.cofactor (1 + N1) x.val j1 * w1 j1 =
      ∑ y : J2, w1 j1 * Minors.cofactor (1 + N1) j1 y.val * w1 y.val := by
    have h1N1_sym : (1 + N1).IsSymm := by
      rw [Matrix.IsSymm, transpose_add, transpose_one, hN1_sym.eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [cofactor_symm h1N1_sym]; ring
  -- Part 4: (x, y) ∈ J2 × J2
  have hpart4 : ∑ x : J2, ∑ y : J2, w1 x.val * Minors.cofactor (1 + N1) x.val y.val * w1 y.val ≤
      (a + a * b + f ^ 2) * (1 + C2).permanent := by
    have hxy (x y : J2) :
        Minors.cofactor (1 + N1) x.val y.val ≤
          (G2 x y + G2 x y * b + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y) * (1 + C2).permanent := by
      rw [cofactor_add_one (Minors.unit hN1_diag j1) x y, hsub1]
      have h1 : Minors.cofactor (1 + C2) x y ≤ G2 x y * (1 + C2).permanent := by
        simpa [hG2_sym.apply y x] using cofactor_le_resolvent_perm hC2_nn hC2_diag hC2_norm x y
      have h2 : ∑ r ∈ Finset.univ.erase x, ∑ c : J2,
            (1 + N1) r.val j1 * (1 + N1) j1 c.val * minor2 (1 + C2) x r y c ≤
          (G2 x y * b + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y) * (1 + C2).permanent := by
        have hstep1 : ∑ r ∈ Finset.univ.erase x, ∑ c : J2,
              (1 + N1) r.val j1 * (1 + N1) j1 c.val * minor2 (1 + C2) x r y c ≤
            ∑ r ∈ Finset.univ.erase x, ∑ c : J2,
              w2 r * w2 c * ((G2 x y * G2 r c + G2 x c * G2 r y) * (1 + C2).permanent) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun c _ => ?_
          have hrx : x ≠ r := (Finset.mem_erase.mp hr).1.symm
          have hr_eq : (1 + N1) r.val j1 = w2 r := by
            rw [Matrix.add_apply, Matrix.one_apply, ite_eq_right r.property, zero_add]
            exact (hs.apply r.val.val j).symm
          have hc_eq : (1 + N1) j1 c.val = w2 c := by
            rw [Matrix.add_apply, Matrix.one_apply, ite_eq_right c.property.symm, zero_add]; rfl
          rw [hr_eq, hc_eq]
          exact mul_le_mul_of_nonneg_left
            (minor2_le_resolvent hC2_sym hC2_nn hC2_diag hC2_norm hrx y c)
            (mul_nonneg (hn j r.val.val) (hn j c.val.val))
        have hstep2 : ∑ r ∈ Finset.univ.erase x, ∑ c : J2,
              w2 r * w2 c * ((G2 x y * G2 r c + G2 x c * G2 r y) * (1 + C2).permanent) ≤
            ∑ r : J2, ∑ c : J2,
              w2 r * w2 c * ((G2 x y * G2 r c + G2 x c * G2 r y) * (1 + C2).permanent) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ =>
            Finset.sum_nonneg fun c _ =>
              mul_nonneg (mul_nonneg (hn j r.val.val) (hn j c.val.val))
                (mul_nonneg (add_nonneg (mul_nonneg (hG2_nn _ _) (hG2_nn _ _))
                  (mul_nonneg (hG2_nn _ _) (hG2_nn _ _))) hperm_nn)
        refine (hstep1.trans hstep2).trans_eq ?_
        have hfact : ∑ r : J2, ∑ c : J2,
              w2 r * w2 c * ((G2 x y * G2 r c + G2 x c * G2 r y) * (1 + C2).permanent) =
            (G2 x y * (w2 ⬝ᵥ (G2 *ᵥ w2)) + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y) * (1 + C2).permanent := by
          have hinner : ∑ r : J2, ∑ c : J2, w2 r * w2 c * (G2 x y * G2 r c + G2 x c * G2 r y) =
              G2 x y * (w2 ⬝ᵥ (G2 *ᵥ w2)) + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
            · rw [mulVec, dotProduct, mulVec, dotProduct, Finset.sum_mul, Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← hG2_sym.apply c y]; ring
          rw [← hinner, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hfact, hb_eq]
      linarith
    have hsum : ∑ x : J2, ∑ y : J2, w1 x.val * Minors.cofactor (1 + N1) x.val y.val * w1 y.val ≤
        ∑ x : J2, ∑ y : J2,
          u2 x * u2 y * (G2 x y + G2 x y * b + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y) * (1 + C2).permanent := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hxy x y) (hn i x.val.val)) (hn i y.val.val)
      refine hmul.trans_eq ?_; dsimp only [w1, u2]; ring
    refine hsum.trans_eq ?_
    have heval : ∑ x : J2, ∑ y : J2,
          u2 x * u2 y * (G2 x y + G2 x y * b + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y) =
        a + a * b + f ^ 2 := by
      have hsplit2 : ∀ x y : J2,
          u2 x * u2 y * (G2 x y + G2 x y * b + (G2 *ᵥ w2) x * (G2 *ᵥ w2) y) =
          (1 + b) * (u2 x * (G2 x y * u2 y)) + (u2 x * (G2 *ᵥ w2) x) * (u2 y * (G2 *ᵥ w2) y) :=
        fun _ _ => by ring
      simp_rw [hsplit2, Finset.sum_add_distrib]
      have s1 : ∑ x : J2, ∑ y : J2, (1 + b) * (u2 x * (G2 x y * u2 y)) = (1 + b) * a := by
        rw [← ha_eq, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
      have s2 : ∑ x : J2, ∑ y : J2, (u2 x * (G2 *ᵥ w2) x) * (u2 y * (G2 *ᵥ w2) y) = f ^ 2 := by
        rw [← hf_eq, dotProduct, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [s1, s2]; ring
    rw [← heval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  rw [hcross_two, hpart2, ← hperm_eq]
  nlinarith [hpart1, hcross_one, hpart4]

end PermanentMinors

section TwoDeletePacket
variable {d b : ℕ}

theorem packetP_ge_one {X : Lists d 4 b} (hu : ∀ r, (Xᴴ * X) r r = 1) (i : Fin b) :
    1 ≤ packetP (Xᴴ * X) i := by
  have hA := posSemidef_conjTranspose_mul_self X
  have hq : packetQ (Xᴴ * X) i = 1 := by simp [packetQ, block, hu]
  rw [← hq]
  exact (packet_sandwich hA i).2

theorem packetP_pos {X : Lists d 4 b} (hu : ∀ r, (Xᴴ * X) r r = 1) (i : Fin b) :
    0 < packetP (Xᴴ * X) i :=
  zero_lt_one.trans_le (packetP_ge_one hu i)

/-- The lower half of (aA.5): `4 * N i j ^ 2 ≤ B_ij`. -/
theorem four_sq_le_B {X : Lists d 4 b} (hu : ∀ r, (Xᴴ * X) r r = 1)
    {L : Matrix (Fin b) (Fin b) ℝ} (hn : ∀ i j, 0 ≤ L i j)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    {P : Fin b → PairCov.Trial d}
    (hP : ∀ i, (P i).T = (packetP (Xᴴ * X) i)⁻¹ • Marginal.density (packet X i))
    {i j : Fin b} (hij : i ≠ j) :
    4 * normalizedEdges (Xᴴ * X) L i j ^ 2 ≤ ((P i).T * (P j).T).trace.re := by
  have hpi : 0 < packetP (Xᴴ * X) i := packetP_pos hu i
  have hpj : 0 < packetP (Xᴴ * X) j := packetP_pos hu j
  have hrec := reciprocal_first X i j
  rw [packet_gram, packet_gram, packet_gram, ← Marginal.density_product] at hrec
  have hcast : (↑(3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [hcast] at hrec
  have hL : L i j ^ 2 ≤ reciprocal X i j ^ 2 := pow_le_pow_left₀ (hn i j) (hw i j hij) 2
  have htr : ((P i).T * (P j).T).trace.re =
      (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j)⁻¹ *
        (Marginal.density (packet X i) * Marginal.density (packet X j)).trace.re := by
    rw [hP i, hP j, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_inv]
  rw [htr, normalizedEdges, Matrix.of_apply, ite_eq_right hij, div_pow,
    sq_sqrt (mul_nonneg hpi.le hpj.le)]
  have hle : 4 * L i j ^ 2 ≤
      (Marginal.density (packet X i) * Marginal.density (packet X j)).trace.re := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (mul_nonneg hpi.le hpj.le))
  linarith [show 4 * (L i j ^ 2 / (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j)) =
    (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j)⁻¹ * (4 * L i j ^ 2) by ring]

/-- `1 + B_ij ≤ packetValue (Xᴴ * X) {i, j} / (packetP i * packetP j)`. -/
theorem one_add_B_le_pair_ratio {X : Lists d 4 b} (hu : ∀ r, (Xᴴ * X) r r = 1)
    {P : Fin b → PairCov.Trial d}
    (hP : ∀ i, (P i).T = (packetP (Xᴴ * X) i)⁻¹ • Marginal.density (packet X i))
    {i j : Fin b} (hij : i ≠ j) :
    1 + ((P i).T * (P j).T).trace.re ≤
      packetValue (Xᴴ * X) {i, j} / (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) := by
  have hA := posSemidef_conjTranspose_mul_self X
  have hpi : 0 < packetP (Xᴴ * X) i := packetP_pos hu i
  have hpj : 0 < packetP (Xᴴ * X) j := packetP_pos hu j
  have hcut := Complex.re_le_re (packets_with_first (pairBlock_psd hA i j))
  have hb00 : block (pairBlock (Xᴴ * X) i j) 0 0 = block (Xᴴ * X) i i := rfl
  have hb01 : block (pairBlock (Xᴴ * X) i j) 0 1 = block (Xᴴ * X) i j := rfl
  have hb11 : block (pairBlock (Xᴴ * X) i j) 1 1 = block (Xᴴ * X) j j := rfl
  rw [hb00, hb01, hb11, Complex.add_re, Complex.mul_re] at hcut
  have him0 : (block (Xᴴ * X) i i).permanent.im = 0 :=
    (Complex.nonneg_iff.mp (permanent_nonneg (block_psd hA i))).2.symm
  rw [him0, zero_mul, sub_zero, ← value_pair (Xᴴ * X) hij,
    packet_gram, packet_gram, packet_gram, ← Marginal.density_product] at hcut
  have htr : ((P i).T * (P j).T).trace.re =
      (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j)⁻¹ *
        (Marginal.density (packet X i) * Marginal.density (packet X j)).trace.re := by
    rw [hP i, hP j, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_inv]
  rw [htr, le_div_iff₀ (mul_pos hpi hpj), add_mul, one_mul, mul_comm _ (packetP _ i * packetP _ j),
    ← mul_assoc, mul_inv_cancel₀ (mul_pos hpi hpj).ne', one_mul]
  exact hcut

/-- Full two-deletion inequality (aA.5) and edge cap `t < 0.4` on a least-order failure. -/
theorem two_delete_bound {X : Lists d 4 b} (hu : ∀ r, (Xᴴ * X) r r = 1)
    {L : Matrix (Fin b) (Fin b) ℝ} (hs : L.IsSymm) (hn : ∀ i j, 0 ≤ L i j)
    (hw : ∀ i j, i ≠ j → L i j ≤ reciprocal X i j)
    {P : Fin b → PairCov.Trial d}
    (hP : ∀ i, (P i).T = (packetP (Xᴴ * X) i)⁻¹ • Marginal.density (packet X i))
    (hnorm : ‖normalizedEdges (Xᴴ * X) L‖ ≤ 7 / 10)
    {i j : Fin b} (hij : i ≠ j)
    (hfail : packetValue (Xᴴ * X) {i, j} / (packetP (Xᴴ * X) i * packetP (Xᴴ * X) j) <
      (1 + normalizedEdges (Xᴴ * X) L).permanent /
        (1 + (normalizedEdges (Xᴴ * X) L).submatrix
          (Subtype.val : {k : Fin b // k ≠ i ∧ k ≠ j} → Fin b) Subtype.val).permanent) :
    let N := normalizedEdges (Xᴴ * X) L
    let t := N i j
    let p := t ^ 2
    let x := (∑ k : Fin b, N i k ^ 2) - p
    let y := (∑ k : Fin b, N j k ^ 2) - p
    let v := x + y
    let H := (7 / 10 : ℝ) * (7 / 10 - t)
    let Astar := min H (v / (2 * (1 - 7 / 10)))
    let Bij := ((P i).T * (P j).T).trace.re
    4 * p ≤ Bij ∧ Bij < p + H ^ 2 + 2 * (Astar + t * (H - Astar)) ∧ t < 4 / 10 := by
  intro N t p x y v H Astar Bij
  have hN_sym : N.IsSymm := Levels.normalized_sym (Xᴴ * X) hs
  have hN_nn : ∀ r s, 0 ≤ N r s := Levels.normalized_nn (Xᴴ * X) hn
  have hN_diag : ∀ r, N r r = 0 := fun r => by simp [N, normalizedEdges]
  have hN_lt1 : ‖N‖ < 1 := hnorm.trans_lt (by norm_num)
  let J := {k : Fin b // k ≠ i ∧ k ≠ j}
  let C : Matrix J J ℝ := N.submatrix Subtype.val Subtype.val
  let u : J → ℝ := fun k => N i k.val
  let w : J → ℝ := fun k => N j k.val
  let G : Matrix J J ℝ := resolvent C 1
  have hC_sym : C.IsSymm := hN_sym.submatrix Subtype.val
  have hC_nn : ∀ r s, 0 ≤ C r s := fun r s => hN_nn r.val s.val
  have hC_norm : ‖C‖ ≤ 7 / 10 := (submatrix_norm_le hN_sym hN_nn Subtype.val_injective).trans hnorm
  have hC_lt1 : ‖C‖ < 1 := hC_norm.trans_lt (by norm_num)
  have hG_sym : G.IsSymm := resolvent_symm hC_sym hC_lt1
  have hG_nn : ∀ r s, 0 ≤ G r s := fun r s => resolvent_nonneg hC_nn hC_lt1 r s
  have hZ_pos : 0 < (1 + C).permanent := by
    rw [perm_rows]
    have h1 : 1 ≤ ∑ g : Perm J, ∏ r : J, (1 + C) r (g r) := by
      have hterm : (1 : ℝ) = ∏ r : J, (1 + C) r ((1 : Perm J) r) := by
        simp [C, hN_diag]
      rw [hterm]
      exact Finset.single_le_sum (fun g _ => Finset.prod_nonneg fun r _ =>
        Minors.nonnegative hC_nn r (g r)) (Finset.mem_univ (1 : Perm J))
    linarith
  let a := u ⬝ᵥ (G *ᵥ u)
  let b' := w ⬝ᵥ (G *ᵥ w)
  let f := u ⬝ᵥ (G *ᵥ w)
  have hZ2 := Z_add_two hN_sym hN_nn hN_diag hN_lt1 hij
  have hratio : (1 + N).permanent / (1 + C).permanent ≤ (1 + a) * (1 + b') + (t + f) ^ 2 :=
    (div_le_iff₀ hZ_pos).mpr hZ2
  have h4p : 4 * p ≤ Bij := four_sq_le_B hu hn hw hP hij
  have h1B := one_add_B_le_pair_ratio hu hP hij
  have h1B_lt : 1 + Bij < (1 + a) * (1 + b') + (t + f) ^ 2 := (h1B.trans_lt hfail).trans_le hratio
  -- Compute vecNormSq u = x, vecNormSq w = y
  have hsplit (g : Fin b → ℝ) : ∑ k : Fin b, g k = g i + g j + ∑ k : J, g k.val := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem, ← add_assoc]
    congr 1
    exact Finset.sum_subtype ((Finset.univ.erase i).erase j)
      (p := fun k => k ≠ i ∧ k ≠ j) (fun k => by simp [Finset.mem_erase, and_comm]) g
  have hx_eq : vecNormSq u = x := by
    dsimp only [vecNormSq, x, u, p, t]
    rw [hsplit (fun k => N i k ^ 2), hN_diag i]; ring
  have hy_eq : vecNormSq w = y := by
    dsimp only [vecNormSq, y, w, p, t]
    rw [hsplit (fun k => N j k ^ 2), hN_diag j, ← hN_sym.apply j i]; ring
  -- Bound a and b' via resolvent_quad_le
  have hinv_le : (1 - ‖C‖)⁻¹ ≤ (1 - 7 / 10 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have ha_le : a ≤ x / (1 - 7 / 10) := by
    have h1 := resolvent_quad_le hC_lt1 u
    rw [hx_eq] at h1
    have hx_nn : 0 ≤ x := hx_eq ▸ vecNormSq_nonneg u
    exact h1.trans ((mul_le_mul_of_nonneg_right hinv_le hx_nn).trans_eq (by ring))
  have hb_le : b' ≤ y / (1 - 7 / 10) := by
    have h1 := resolvent_quad_le hC_lt1 w
    rw [hy_eq] at h1
    have hy_nn : 0 ≤ y := hy_eq ▸ vecNormSq_nonneg w
    exact h1.trans ((mul_le_mul_of_nonneg_right hinv_le hy_nn).trans_eq (by ring))
  -- Bound A0 + f ≤ H via schur_two_resolvent
  let A0 := (a + b') / 2
  have hf_nn : 0 ≤ f := Finset.sum_nonneg fun r _ =>
    mul_nonneg (hN_nn i r.val) (show 0 ≤ ∑ s : J, G r s * w s from
      Finset.sum_nonneg fun s _ => mul_nonneg (hG_nn r s) (hN_nn j s.val))
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun r _ =>
    mul_nonneg (hN_nn i r.val) (show 0 ≤ ∑ s : J, G r s * u s from
      Finset.sum_nonneg fun s _ => mul_nonneg (hG_nn r s) (hN_nn i s.val))
  have hb_nn : 0 ≤ b' := Finset.sum_nonneg fun r _ =>
    mul_nonneg (hN_nn j r.val) (show 0 ≤ ∑ s : J, G r s * w s from
      Finset.sum_nonneg fun s _ => mul_nonneg (hG_nn r s) (hN_nn j s.val))
  have hA0_nn : 0 ≤ A0 := by dsimp only [A0]; linarith only [ha_nn, hb_nn]
  have hschur := schur_two_resolvent hN_sym hN_nn hN_diag (by norm_num : (0 : ℝ) < 7 / 10)
    hnorm (by norm_num) hij
  have huw_expand : (u + w) ⬝ᵥ (G *ᵥ (u + w)) = 2 * (A0 + f) := by
    have hwGu : w ⬝ᵥ (G *ᵥ u) = f := by
      dsimp only [f]
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hG_sym.eq]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hwGu]
    dsimp only [A0, a, b', f]; ring
  have hAf_le : A0 + f ≤ H := by
    dsimp only at hschur
    have hH2 : 2 * (7 / 10 : ℝ) * (7 / 10 - t) = 2 * H := by dsimp only [H]; ring
    linarith only [hschur, huw_expand, hH2]
  have hA0_le : A0 ≤ Astar := by
    refine le_min (by linarith only [hAf_le, hf_nn]) ?_
    have hdiv : (x + y) / (2 * (1 - 7 / 10 : ℝ)) =
        (x / (1 - 7 / 10) + y / (1 - 7 / 10)) / 2 := by ring
    dsimp only [A0, v]
    linarith only [ha_le, hb_le, hdiv]
  have ht_le : t ≤ 7 / 10 := by
    have hrow := row_energy_le hN_sym i
    have hsq : t ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := by
      have h1 : t ^ 2 ≤ ∑ k : Fin b, N i k ^ 2 :=
        Finset.single_le_sum (f := fun k => N i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ‖N‖ ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg N) hnorm 2
      linarith only [h1, hrow, h2]
    exact le_of_sq_le_sq hsq (by norm_num)
  have ht_nn : 0 ≤ t := hN_nn i j
  have hab_le : a * b' ≤ A0 ^ 2 := by
    dsimp only [A0]; nlinarith only [sq_nonneg (a - b')]
  have hH_sq : a * b' + f ^ 2 ≤ H ^ 2 := by
    have h1 : A0 ^ 2 + f ^ 2 ≤ (A0 + f) ^ 2 := by nlinarith only [hA0_nn, hf_nn]
    have h2 : (A0 + f) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by linarith only [hA0_nn, hf_nn]) hAf_le 2
    linarith only [hab_le, h1, h2]
  have hlin : A0 + t * f ≤ Astar + t * (H - Astar) := by
    have h1 : A0 + t * f ≤ A0 + t * (H - A0) := by nlinarith only [hAf_le, ht_nn]
    have h2 : A0 + t * (H - A0) ≤ Astar + t * (H - Astar) := by nlinarith only [hA0_le, ht_le]
    linarith only [h1, h2]
  have hB_lt : Bij < p + H ^ 2 + 2 * (Astar + t * (H - Astar)) := by
    have hexp : (1 + a) * (1 + b') + (t + f) ^ 2 =
        1 + p + (a * b' + f ^ 2) + 2 * (A0 + t * f) := by
      dsimp only [A0, p]; ring
    linarith only [h1B_lt, hexp, hH_sq, hlin]
  have ht_lt : t < 4 / 10 := by
    by_contra hge; push Not at hge
    have hAstar_le : Astar ≤ H := min_le_left _ _
    have hcomb : Astar + t * (H - Astar) ≤ H := by nlinarith only [hAstar_le, ht_le]
    have h3t : 3 * t ^ 2 < H ^ 2 + 2 * H := by
      dsimp only [p] at h4p hB_lt
      linarith only [h4p, hB_lt, hcomb]
    have hH_le : H ≤ (7 / 10 : ℝ) * (7 / 10 - 4 / 10) := by
      dsimp only [H]; linarith only [hge]
    have hH_nn : 0 ≤ H := by
      dsimp only [H]; linarith only [ht_le]
    nlinarith only [h3t, hH_le, hH_nn, hge]
  exact ⟨h4p, hB_lt, ht_lt⟩

end TwoDeletePacket
end Low
end Lieb
