module

public import LiebMasterReductionLean.LowTwoDelete

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical Matrix.Norms.L2Operator
namespace Lieb

namespace Low
open Real Filter Topology

section SimplePathWalks
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Permanent of `(1 + C)` restricted to a principal subset `S`. -/
def permSub (C : Matrix I I ℝ) (S : Finset I) : ℝ :=
  ((1 + C).submatrix (Subtype.val : ↥S → I) Subtype.val).permanent

/-- Cofactor of `(1 + C)` restricted to `S` at `j, k ∈ S`. -/
def cofSub (C : Matrix I I ℝ) (S : Finset I) (j k : I) : ℝ :=
  if h : j ∈ S ∧ k ∈ S then
    Minors.cofactor ((1 + C).submatrix (Subtype.val : ↥S → I) Subtype.val) ⟨j, h.1⟩ ⟨k, h.2⟩
  else 0

def bVal (C : Matrix I I ℝ) (j : I) : ℝ := ∑ k : I, C j k ^ 2

def rho (C : Matrix I I ℝ) (ℓ : ℝ) (j : I) : ℝ := √(1 + bVal C j / (1 + ℓ ^ 2))

def nbB (C : Matrix I I ℝ) (ℓ : ℝ) : Matrix I I ℝ :=
  Matrix.of fun j k => C j k / √(rho C ℓ j * rho C ℓ k)

theorem permSub_univ (C : Matrix I I ℝ) : permSub C Finset.univ = (1 + C).permanent := by
  let e : ↥(Finset.univ : Finset I) ≃ I :=
    ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
  exact permanent_submatrix_equiv (1 + C) e

omit [Fintype I] in
theorem sub_one_add (C : Matrix I I ℝ) (S : Finset I) :
    (1 + C).submatrix (Subtype.val : ↥S → I) Subtype.val =
      (1 : Matrix ↥S ↥S ℝ) + C.submatrix (Subtype.val : ↥S → I) Subtype.val := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · have hv : a.val ≠ b.val := fun e => h (Subtype.ext e)
    simp [h, hv]

omit [Fintype I] in
theorem permSub_pos {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) (hd : ∀ i, C i i = 0)
    (S : Finset I) : 0 < permSub C S := by
  unfold permSub
  rw [sub_one_add, perm_rows]
  have h1 : (1 : ℝ) ≤ ∑ g : Perm ↥S,
      ∏ r : ↥S, (1 + C.submatrix (Subtype.val : ↥S → I) Subtype.val) r (g r) := by
    have ht : (1 : ℝ) = ∏ r : ↥S,
        (1 + C.submatrix (Subtype.val : ↥S → I) Subtype.val) r ((1 : Perm ↥S) r) := by
      simp [hd]
    rw [ht]
    exact Finset.single_le_sum (fun g _ => Finset.prod_nonneg fun r _ =>
      Minors.nonnegative (fun a b => hn a.val b.val) r (g r)) (Finset.mem_univ (1 : Perm ↥S))
  linarith

omit [Fintype I] in
theorem permSub_erase_equiv (C : Matrix I I ℝ) {S : Finset I} {j : I} (hj : j ∈ S) :
    let J := {x : ↥S // x ≠ ⟨j, hj⟩}
    ((1 + C.submatrix (Subtype.val : ↥S → I) Subtype.val).submatrix
      (Subtype.val : J → ↥S) Subtype.val).permanent = permSub C (S.erase j) := by
  intro J
  let e : J ≃ ↥(S.erase j) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h => x.property (Subtype.ext h), x.val.property⟩⟩
      invFun := fun y => ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩,
        fun h => (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmat : ((1 + C.submatrix (Subtype.val : ↥S → I) Subtype.val).submatrix
      (Subtype.val : J → ↥S) Subtype.val) =
      ((1 + C).submatrix (Subtype.val : ↥(S.erase j) → I) Subtype.val).submatrix e e := by
    ext a b
    by_cases h : a = b
    · subst h; simp [e]
    · have hv1 : a.val ≠ b.val := fun h' => h (Subtype.ext h')
      have hv2 : a.val.val ≠ b.val.val := fun h' => hv1 (Subtype.ext h')
      simp [e, hv1, hv2]
  rw [hmat]
  exact permanent_submatrix_equiv _ e

theorem permSub_erase_le_mul {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1)
    {S : Finset I} {j : I} (hj : j ∈ S) :
    permSub C S ≤ (1 + ℓ ^ 2) * permSub C (S.erase j) := by
  nth_rw 1 [permSub]
  rw [sub_one_add]
  let CS : Matrix ↥S ↥S ℝ := C.submatrix Subtype.val Subtype.val
  have hCS_sym : CS.IsSymm := hs.submatrix Subtype.val
  have hCS_nn : ∀ a b, 0 ≤ CS a b := fun a b => hn a.val b.val
  have hCS_diag : ∀ a, CS a a = 0 := fun a => hd a.val
  have hCS_norm : ‖CS‖ ≤ ℓ := (submatrix_norm_le hs hn Subtype.val_injective).trans hC
  let J := {x : ↥S // x ≠ ⟨j, hj⟩}
  let C' : Matrix J J ℝ := CS.submatrix Subtype.val Subtype.val
  let w : J → ℝ := fun k => CS ⟨j, hj⟩ k.val
  have hC'_sym : C'.IsSymm := hCS_sym.submatrix Subtype.val
  have hC'_nn : ∀ a b, 0 ≤ C' a b := fun a b => hCS_nn a.val b.val
  have hC'_diag : ∀ a, C' a a = 0 := fun a => hCS_diag a.val
  have hC'_norm : ‖C'‖ < 1 :=
    ((submatrix_norm_le hCS_sym hCS_nn Subtype.val_injective).trans hCS_norm).trans_lt hℓ1
  have hG_sym : (resolvent C' 1).IsSymm := resolvent_symm hC'_sym hC'_norm
  rw [Z_add_one hCS_sym hCS_diag ⟨j, hj⟩]
  have hperm_eq : (1 + C').permanent = permSub C (S.erase j) := by
    have h1 : 1 + C' = (1 + CS).submatrix (Subtype.val : J → ↥S) Subtype.val := by
      ext a b
      by_cases h : a = b
      · subst h; simp [C']
      · have hv : a.val ≠ b.val := fun e => h (Subtype.ext e)
        simp [C', h, hv]
    rw [h1]
    exact permSub_erase_equiv C hj
  change (1 + C').permanent + ∑ k : J, ∑ l : J, w k * Minors.cofactor (1 + C') k l * w l ≤ _
  have hsum : ∑ k : J, ∑ l : J, w k * Minors.cofactor (1 + C') k l * w l ≤
      (w ⬝ᵥ (resolvent C' 1 *ᵥ w)) * (1 + C').permanent := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have hc := cofactor_le_resolvent_perm hC'_nn hC'_diag hC'_norm k l
    rw [← hG_sym.apply l k] at hc
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (hn j k.val.val)) (hn j l.val.val)
    refine hmul.trans_eq ?_; simp only [w, CS, Matrix.submatrix_apply]; ring
  have hquad : w ⬝ᵥ (resolvent C' 1 *ᵥ w) ≤ ℓ ^ 2 := by
    rcases hℓ0.eq_or_lt with rfl | hℓp
    · have h0 : ∀ a b, CS a b = 0 := fun a b => by
        have hrow := row_energy_le hCS_sym a
        have hsq : CS a b ^ 2 ≤ 0 := by
          have h1 := Finset.single_le_sum (f := fun r => CS a r ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
          have h2 : ‖CS‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg CS]
          linarith
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have hw0 : ∀ k : J, w k = 0 := fun k => h0 ⟨j, hj⟩ k.val
      simp [dotProduct, hw0]
    · exact schur_one_resolvent hCS_sym hCS_nn hCS_diag hℓp hCS_norm hℓ1 ⟨j, hj⟩
  have hperm_nn : 0 ≤ (1 + C').permanent := by
    rw [hperm_eq]; exact (permSub_pos hn hd _).le
  rw [← hperm_eq]
  nlinarith

theorem permSub_erase_lower {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1)
    {S : Finset I} {j : I} (hj : j ∈ S) :
    (1 + (∑ u ∈ S.erase j, C j u ^ 2) / (1 + ℓ ^ 2)) * permSub C (S.erase j) ≤ permSub C S := by
  nth_rw 2 [permSub]
  rw [sub_one_add]
  let CS : Matrix ↥S ↥S ℝ := C.submatrix Subtype.val Subtype.val
  have hCS_sym : CS.IsSymm := hs.submatrix Subtype.val
  have hCS_nn : ∀ a b, 0 ≤ CS a b := fun a b => hn a.val b.val
  have hCS_diag : ∀ a, CS a a = 0 := fun a => hd a.val
  let J := {x : ↥S // x ≠ ⟨j, hj⟩}
  let C' : Matrix J J ℝ := CS.submatrix Subtype.val Subtype.val
  let w : J → ℝ := fun k => CS ⟨j, hj⟩ k.val
  rw [Z_add_one hCS_sym hCS_diag ⟨j, hj⟩]
  have hperm_eq : (1 + C').permanent = permSub C (S.erase j) := by
    have h1 : 1 + C' = (1 + CS).submatrix (Subtype.val : J → ↥S) Subtype.val := by
      ext a b
      by_cases h : a = b
      · subst h; simp [C']
      · have hv : a.val ≠ b.val := fun e => h (Subtype.ext e)
        simp [C', h, hv]
    rw [h1]; exact permSub_erase_equiv C hj
  change _ ≤ (1 + C').permanent + ∑ k : J, ∑ l : J, w k * Minors.cofactor (1 + C') k l * w l
  have hC'_nn : ∀ a b, 0 ≤ C' a b := fun a b => hn a.val.val b.val.val
  have hdiag_le : ∑ k : J, w k ^ 2 * Minors.cofactor (1 + C') k k ≤
      ∑ k : J, ∑ l : J, w k * Minors.cofactor (1 + C') k l * w l := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := Finset.single_le_sum (f := fun l : J => w k * Minors.cofactor (1 + C') k l * w l)
      (fun l _ => mul_nonneg (mul_nonneg (hn j k.val.val)
        (Minors.nonneg (Minors.nonnegative hC'_nn) k l)) (hn j l.val.val))
      (Finset.mem_univ k)
    linarith [show w k * Minors.cofactor (1 + C') k k * w k = w k ^ 2 * Minors.cofactor (1 + C') k k by ring]
  have hterm_ge (k : J) :
      permSub C (S.erase j) / (1 + ℓ ^ 2) ≤ Minors.cofactor (1 + C') k k := by
    have hke : k.val.val ∈ S.erase j :=
      Finset.mem_erase.mpr ⟨fun h => k.property (Subtype.ext h), k.val.property⟩
    have hc_eq : Minors.cofactor (1 + C') k k = permSub C ((S.erase j).erase k.val.val) := by
      rw [cofactor_diag_eq_sub]
      let e : {x : J // x ≠ k} ≃ ↥((S.erase j).erase k.val.val) :=
        { toFun := fun x => ⟨x.val.val.val, Finset.mem_erase.mpr
            ⟨fun h => x.property (Subtype.ext (Subtype.ext h)),
              Finset.mem_erase.mpr ⟨fun h => x.val.property (Subtype.ext h), x.val.val.property⟩⟩⟩
          invFun := fun y => ⟨⟨⟨y.val, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y.property)⟩,
            fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase y.property)).1 (congrArg Subtype.val h)⟩,
            fun h => (Finset.mem_erase.mp y.property).1 (congrArg (fun z : J => z.val.val) h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hmat : (1 + C').submatrix (Subtype.val : {x : J // x ≠ k} → J) Subtype.val =
          ((1 + C).submatrix (Subtype.val : ↥((S.erase j).erase k.val.val) → I) Subtype.val).submatrix e e := by
        ext a b
        by_cases h : a = b
        · subst h; simp [C', CS, e]
        · have hv1 : a.val ≠ b.val := fun e' => h (Subtype.ext e')
          have hv2 : a.val.val.val ≠ b.val.val.val := fun e' => hv1 (Subtype.ext (Subtype.ext e'))
          simp [C', CS, e, hv1, hv2]
      rw [hmat]; exact permanent_submatrix_equiv _ e
    rw [hc_eq, div_le_iff₀ (by positivity)]
    exact (permSub_erase_le_mul hs hn hd hℓ0 hC hℓ1 hke).trans_eq (mul_comm _ _)
  have hsum_ge : (∑ u ∈ S.erase j, C j u ^ 2) / (1 + ℓ ^ 2) * permSub C (S.erase j) ≤
      ∑ k : J, w k ^ 2 * Minors.cofactor (1 + C') k k := by
    have hsum_w : ∑ k : J, w k ^ 2 = ∑ u ∈ S.erase j, C j u ^ 2 := by
      refine Finset.sum_bij (fun k _ => k.val.val)
        (fun k _ => Finset.mem_erase.mpr ⟨fun h => k.property (Subtype.ext h), k.val.property⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
        (fun u hu => ⟨⟨⟨u, Finset.mem_of_mem_erase hu⟩,
          fun h => (Finset.mem_erase.mp hu).1 (congrArg Subtype.val h)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [← hsum_w, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hterm_ge k) (sq_nonneg (w k))
    linarith [show w k ^ 2 / (1 + ℓ ^ 2) * permSub C (S.erase j) =
      w k ^ 2 * (permSub C (S.erase j) / (1 + ℓ ^ 2)) by ring]
  rw [add_mul, one_mul, ← hperm_eq]
  rw [← hperm_eq] at hsum_ge
  linarith

def fwdFactor (C : Matrix I I ℝ) (ℓ : ℝ) : List I → Finset I → ℝ
  | [], _ => 1
  | v :: t, A => (1 + (∑ u ∈ A ∪ t.toFinset, C v u ^ 2) / (1 + ℓ ^ 2)) * fwdFactor C ℓ t A

omit [Fintype I] in
theorem fwdFactor_pos (C : Matrix I I ℝ) (ℓ : ℝ) (L : List I) (A : Finset I) :
    0 < fwdFactor C ℓ L A := by
  induction L with
  | nil => simp [fwdFactor]
  | cons v t ih =>
    unfold fwdFactor
    have h1 : 0 ≤ (∑ u ∈ A ∪ t.toFinset, C v u ^ 2) / (1 + ℓ ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact mul_pos (by linarith) ih

omit [Fintype I] in
theorem fwdFactor_append (C : Matrix I I ℝ) (ℓ : ℝ) (L1 L2 : List I) (A : Finset I) :
    fwdFactor C ℓ (L1 ++ L2) A = fwdFactor C ℓ L1 (A ∪ L2.toFinset) * fwdFactor C ℓ L2 A := by
  induction L1 with
  | nil => simp [fwdFactor]
  | cons v t ih =>
    simp only [List.cons_append, fwdFactor, ih, List.toFinset_append, ← mul_assoc]
    congr 2
    have hU : A ∪ (t.toFinset ∪ L2.toFinset) = A ∪ L2.toFinset ∪ t.toFinset := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [hU]

theorem fwdFactor_permSub_le {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) :
    ∀ L : List I, L.Nodup → ∀ A : Finset I, Disjoint L.toFinset A →
      fwdFactor C ℓ L A * permSub C A ≤ permSub C (A ∪ L.toFinset) := by
  intro L
  induction L with
  | nil => intro _ A _; simp [fwdFactor]
  | cons v t ih =>
    intro hnd A hdisj
    rw [List.nodup_cons] at hnd
    have hv_notA : v ∉ A := fun h =>
      Finset.disjoint_left.mp hdisj (by simp) h
    have hdisj_t : Disjoint t.toFinset A :=
      Finset.disjoint_left.mpr fun x hx => Finset.disjoint_left.mp hdisj (by simp [hx])
    have hv_mem : v ∈ A ∪ (v :: t).toFinset := by simp
    have herase : (A ∪ (v :: t).toFinset).erase v = A ∪ t.toFinset := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      constructor
      · rintro ⟨hne, hA | rfl | ht⟩
        · exact Or.inl hA
        · exact absurd rfl hne
        · exact Or.inr ht
      · rintro (hA | ht)
        · exact ⟨fun h => hv_notA (h ▸ hA), Or.inl hA⟩
        · exact ⟨fun h => hnd.1 (List.mem_toFinset.mp (h ▸ ht)), Or.inr (Or.inr ht)⟩
    have hlow := permSub_erase_lower hs hn hd hℓ0 hC hℓ1 hv_mem
    rw [herase] at hlow
    have hih := ih hnd.2 A hdisj_t
    unfold fwdFactor
    rw [mul_assoc]
    have hfac_nn : 0 ≤ 1 + (∑ u ∈ A ∪ t.toFinset, C v u ^ 2) / (1 + ℓ ^ 2) :=
      add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hih hfac_nn).trans hlow

theorem fwd_rev_prod_ge {C : Matrix I I ℝ} (hd : ∀ i, C i i = 0) (ℓ : ℝ) :
    ∀ Q : List I, ∀ P : List I, (P ++ Q).Nodup →
      let A := Finset.univ \ (P ++ Q).toFinset
      ∏ v ∈ Q.toFinset, rho C ℓ v ^ 2 ≤
        fwdFactor C ℓ Q A * fwdFactor C ℓ Q.reverse (A ∪ P.toFinset) := by
  intro Q
  induction Q with
  | nil => intro P _; simp [fwdFactor]
  | cons w t ih =>
    intro P hnd A
    have hnd_step : ((P ++ [w]) ++ t).Nodup := by simpa [List.append_assoc] using hnd
    have hA_eq : Finset.univ \ ((P ++ [w]) ++ t).toFinset = A := by
      dsimp only [A]; congr 1; ext x; simp
    have hih := ih (P ++ [w]) hnd_step
    rw [hA_eq] at hih
    have hw_not_t : w ∉ t.toFinset := by
      have h1 := List.nodup_append.mp hnd
      have h2 := (List.nodup_cons.mp h1.2.1).1
      simpa using h2
    have hw_not_P : w ∉ P.toFinset := by
      have h1 := List.nodup_append.mp hnd
      intro hwP
      exact h1.2.2 w (List.mem_toFinset.mp hwP) w (List.mem_cons_self) rfl
    rw [List.toFinset_cons, Finset.prod_insert hw_not_t]
    rw [fwdFactor, List.reverse_cons, fwdFactor_append]
    have hrev_w : fwdFactor C ℓ [w] (A ∪ P.toFinset) =
        1 + (∑ u ∈ A ∪ P.toFinset, C w u ^ 2) / (1 + ℓ ^ 2) := by
      simp [fwdFactor]
    have hAPw : A ∪ P.toFinset ∪ [w].toFinset = A ∪ (P ++ [w]).toFinset := by
      ext x; simp only [Finset.mem_union, List.toFinset_cons, List.toFinset_nil,
        List.toFinset_append, Finset.mem_insert, Finset.notMem_empty, or_false]; tauto
    rw [hrev_w, hAPw]
    -- Show (1 + s1/Π) * (1 + s2/Π) ≥ rho w ^ 2
    have hcov : Finset.univ.erase w ⊆ (A ∪ t.toFinset) ∪ (A ∪ P.toFinset) := by
      intro u hu
      have huw : u ≠ w := (Finset.mem_erase.mp hu).1
      simp only [Finset.mem_union]
      by_cases hmem : u ∈ (P ++ w :: t).toFinset
      · simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert] at hmem
        rcases hmem with hP | rfl | ht
        · exact Or.inr (Or.inr hP)
        · exact absurd rfl huw
        · exact Or.inl (Or.inr ht)
      · exact Or.inl (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hmem⟩))
    have hsum_ge : bVal C w ≤ (∑ u ∈ A ∪ t.toFinset, C w u ^ 2) + (∑ u ∈ A ∪ P.toFinset, C w u ^ 2) := by
      have hb : bVal C w = ∑ u ∈ Finset.univ.erase w, C w u ^ 2 := by
        unfold bVal
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), hd w, zero_pow (by norm_num), zero_add]
      rw [hb]
      have h1 : ∑ u ∈ Finset.univ.erase w, C w u ^ 2 ≤
          ∑ u ∈ (A ∪ t.toFinset) ∪ (A ∪ P.toFinset), C w u ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => sq_nonneg _
      have h2 := Finset.sum_union_inter (s₁ := A ∪ t.toFinset) (s₂ := A ∪ P.toFinset) (f := fun u => C w u ^ 2)
      have h3 : 0 ≤ ∑ u ∈ (A ∪ t.toFinset) ∩ (A ∪ P.toFinset), C w u ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hrho_le : rho C ℓ w ^ 2 ≤
        (1 + (∑ u ∈ A ∪ t.toFinset, C w u ^ 2) / (1 + ℓ ^ 2)) *
        (1 + (∑ u ∈ A ∪ P.toFinset, C w u ^ 2) / (1 + ℓ ^ 2)) := by
      unfold rho
      have hnn : 0 ≤ 1 + bVal C w / (1 + ℓ ^ 2) :=
        add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      rw [sq_sqrt hnn]
      have h1 : 0 ≤ (∑ u ∈ A ∪ t.toFinset, C w u ^ 2) / (1 + ℓ ^ 2) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have h2 : 0 ≤ (∑ u ∈ A ∪ P.toFinset, C w u ^ 2) / (1 + ℓ ^ 2) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hdiv : bVal C w / (1 + ℓ ^ 2) ≤
          (∑ u ∈ A ∪ t.toFinset, C w u ^ 2) / (1 + ℓ ^ 2) +
          (∑ u ∈ A ∪ P.toFinset, C w u ^ 2) / (1 + ℓ ^ 2) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hsum_ge (by positivity)
      nlinarith
    have hmul := mul_le_mul hrho_le hih
      (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
        (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))))
    refine hmul.trans_eq ?_; ring

theorem permSub_path_lower {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1)
    {L : List I} (hnd : L.Nodup) :
    (∏ v ∈ L.toFinset, rho C ℓ v) * permSub C (Finset.univ \ L.toFinset) ≤ permSub C Finset.univ := by
  let A := Finset.univ \ L.toFinset
  have hdisj : Disjoint L.toFinset A := Finset.disjoint_sdiff
  have hunion : A ∪ L.toFinset = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have h1 : fwdFactor C ℓ L A * permSub C A ≤ permSub C Finset.univ := by
    rw [← hunion]; exact fwdFactor_permSub_le hs hn hd hℓ0 hC hℓ1 L hnd A hdisj
  have hdisj_rev : Disjoint L.reverse.toFinset A := by simpa using hdisj
  have hunion_rev : A ∪ L.reverse.toFinset = Finset.univ := by simpa using hunion
  have h2 : fwdFactor C ℓ L.reverse A * permSub C A ≤ permSub C Finset.univ := by
    rw [← hunion_rev]
    exact fwdFactor_permSub_le hs hn hd hℓ0 hC hℓ1 L.reverse (List.nodup_reverse.mpr hnd) A hdisj_rev
  have hprod := fwd_rev_prod_ge hd ℓ L [] hnd
  simp only [List.nil_append, List.toFinset_nil, Finset.union_empty] at hprod
  have hsq : ((∏ v ∈ L.toFinset, rho C ℓ v) * permSub C A) ^ 2 ≤ permSub C Finset.univ ^ 2 := by
    rw [mul_pow, ← Finset.prod_pow]
    have h3 : (∏ v ∈ L.toFinset, rho C ℓ v ^ 2) * permSub C A ^ 2 ≤
        (fwdFactor C ℓ L A * fwdFactor C ℓ L.reverse A) * permSub C A ^ 2 :=
      mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    have h4 : (fwdFactor C ℓ L A * permSub C A) * (fwdFactor C ℓ L.reverse A * permSub C A) ≤
        permSub C Finset.univ * permSub C Finset.univ :=
      mul_le_mul h1 h2 (mul_nonneg (fwdFactor_pos C ℓ L.reverse A).le (permSub_pos hn hd A).le)
        (permSub_pos hn hd Finset.univ).le
    linarith
  exact le_of_sq_le_sq hsq (permSub_pos hn hd Finset.univ).le

/-- Non-backtracking walk steps of length `n` with forbidden first step `k`. -/
def Fstep (B : Matrix I I ℝ) : ℕ → I → I → I → ℝ
  | 0, j, _, t => if j = t then 1 else 0
  | n + 1, j, k, t => ∑ r ∈ Finset.univ.erase k, B j r * Fstep B n r j t

/-- Non-backtracking walk steps of length `n` with no forbidden first step. -/
def Hstep (B : Matrix I I ℝ) : ℕ → I → I → ℝ
  | 0, j, t => if j = t then 1 else 0
  | n + 1, j, t => ∑ r : I, B j r * Fstep B n r j t

def Fsum (B : Matrix I I ℝ) (N : ℕ) (j k t : I) : ℝ := ∑ n ∈ Finset.range N, Fstep B n j k t
def Hsum (B : Matrix I I ℝ) (N : ℕ) (j t : I) : ℝ := ∑ n ∈ Finset.range N, Hstep B n j t

theorem Fstep_nonneg {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) :
    ∀ n j k t, 0 ≤ Fstep B n j k t := by
  intro n
  induction n with
  | zero => intro j _ t; simp [Fstep]; split_ifs <;> norm_num
  | succ n ih =>
    intro j k t
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hn j r) (ih r j t)

theorem Hstep_nonneg {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) :
    ∀ n j t, 0 ≤ Hstep B n j t := by
  intro n
  cases n with
  | zero => intro j t; simp [Hstep]; split_ifs <;> norm_num
  | succ n =>
    intro j t
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hn j r) (Fstep_nonneg hn n r j t)

theorem Fstep_le_Hstep {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (n : ℕ) (j k t : I) :
    Fstep B n j k t ≤ Hstep B n j t := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ =>
      mul_nonneg (hn j r) (Fstep_nonneg hn n r j t)

theorem Hstep_le_pow {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) :
    ∀ n j t, Hstep B n j t ≤ (B ^ n) j t := by
  intro n
  induction n with
  | zero => intro j t; by_cases h : j = t <;> simp [Hstep, h]
  | succ n ih =>
    intro j t
    rw [Hstep, pow_succ', Matrix.mul_apply]
    exact Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((Fstep_le_Hstep hn n r j t).trans (ih r t)) (hn j r)

theorem Hsum_mono {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (j t : I) :
    Monotone (fun N => Hsum B N j t) :=
  monotone_nat_of_le_succ fun N => by
    unfold Hsum; rw [Finset.sum_range_succ]; linarith [Hstep_nonneg hn N j t]

theorem Fsum_mono {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (j k t : I) :
    Monotone (fun N => Fsum B N j k t) :=
  monotone_nat_of_le_succ fun N => by
    unfold Fsum; rw [Finset.sum_range_succ]; linarith [Fstep_nonneg hn N j k t]

theorem Hsum_le_resolvent {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1)
    (N : ℕ) (j t : I) : Hsum B N j t ≤ resolvent B 1 j t := by
  have h1 : Hsum B N j t ≤ (∑ n ∈ Finset.range N, B ^ n) j t := by
    rw [Matrix.sum_apply]; exact Finset.sum_le_sum fun n _ => Hstep_le_pow hn n j t
  have h2 : (∑ n ∈ Finset.range N, B ^ n) j t ≤ resolvent B 1 j t := by
    have ht := partial_sum_tendsto hB j t
    simp only [inv_one, one_smul, one_mul] at ht
    refine ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun n _ _ =>
      pow_nonneg_entry hn n j t
  exact h1.trans h2

theorem Fsum_le_resolvent {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1)
    (N : ℕ) (j k t : I) : Fsum B N j k t ≤ resolvent B 1 j t :=
  (Finset.sum_le_sum fun n _ => Fstep_le_Hstep hn n j k t).trans (Hsum_le_resolvent hn hB N j t)

def Hinf (B : Matrix I I ℝ) (j t : I) : ℝ := ⨆ N : ℕ, Hsum B N j t
def Finf (B : Matrix I I ℝ) (j k t : I) : ℝ := ⨆ N : ℕ, Fsum B N j k t

theorem Hsum_tendsto {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1) (j t : I) :
    Tendsto (fun N => Hsum B N j t) atTop (nhds (Hinf B j t)) :=
  tendsto_atTop_ciSup (Hsum_mono hn j t) ⟨resolvent B 1 j t, by rintro _ ⟨N, rfl⟩; exact Hsum_le_resolvent hn hB N j t⟩

theorem Fsum_tendsto {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1) (j k t : I) :
    Tendsto (fun N => Fsum B N j k t) atTop (nhds (Finf B j k t)) :=
  tendsto_atTop_ciSup (Fsum_mono hn j k t) ⟨resolvent B 1 j t, by rintro _ ⟨N, rfl⟩; exact Fsum_le_resolvent hn hB N j k t⟩

theorem Hsum_le_Hinf {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1) (N : ℕ) (j t : I) :
    Hsum B N j t ≤ Hinf B j t :=
  le_ciSup ⟨resolvent B 1 j t, by rintro _ ⟨M, rfl⟩; exact Hsum_le_resolvent hn hB M j t⟩ N

theorem Hinf_eq_Finf_add {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1) (j k t : I) :
    Hinf B j t = Finf B j k t + B j k * Finf B k j t := by
  have heq (N : ℕ) : Hsum B (N + 1) j t = Fsum B (N + 1) j k t + B j k * Fsum B N k j t := by
    induction N with
    | zero => simp [Hsum, Fsum, Hstep, Fstep]
    | succ N ih =>
      have hH : Hsum B (N + 1 + 1) j t = Hsum B (N + 1) j t + Hstep B (N + 1) j t :=
        Finset.sum_range_succ _ _
      have hF1 : Fsum B (N + 1 + 1) j k t = Fsum B (N + 1) j k t + Fstep B (N + 1) j k t :=
        Finset.sum_range_succ _ _
      have hF2 : Fsum B (N + 1) k j t = Fsum B N k j t + Fstep B N k j t :=
        Finset.sum_range_succ _ _
      have hstep : Hstep B (N + 1) j t = Fstep B (N + 1) j k t + B j k * Fstep B N k j t := by
        rw [Hstep, Fstep, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
      rw [hH, hF1, hF2, ih, hstep]; ring
  have ht1 : Tendsto (fun N => Hsum B (N + 1) j t) atTop (nhds (Hinf B j t)) :=
    (Hsum_tendsto hn hB j t).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N => Fsum B (N + 1) j k t + B j k * Fsum B N k j t) atTop
      (nhds (Finf B j k t + B j k * Finf B k j t)) :=
    ((Fsum_tendsto hn hB j k t).comp (tendsto_add_atTop_nat 1)).add
      ((Fsum_tendsto hn hB k j t).const_mul (B j k))
  exact tendsto_nhds_unique ht1 (by simpa [heq] using ht2)

theorem Hinf_eq_delta_add {B : Matrix I I ℝ} (hn : ∀ a b, 0 ≤ B a b) (hB : ‖B‖ < 1) (j t : I) :
    Hinf B j t = (if j = t then 1 else 0) + ∑ r : I, B j r * Finf B r j t := by
  have heq (N : ℕ) : Hsum B (N + 1) j t =
      (if j = t then 1 else 0) + ∑ r : I, B j r * Fsum B N r j t := by
    induction N with
    | zero => simp [Hsum, Fsum, Hstep]
    | succ N ih =>
      have hH : Hsum B (N + 2) j t = Hsum B (N + 1) j t + Hstep B (N + 1) j t :=
        Finset.sum_range_succ _ _
      have hsum_r : ∑ r : I, B j r * Fsum B (N + 1) r j t =
          (∑ r : I, B j r * Fsum B N r j t) + ∑ r : I, B j r * Fstep B N r j t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fsum, Finset.sum_range_succ, mul_add]; rfl
      rw [hH, ih, hsum_r, Hstep]; ring
  have ht1 : Tendsto (fun N => Hsum B (N + 1) j t) atTop (nhds (Hinf B j t)) :=
    (Hsum_tendsto hn hB j t).comp (tendsto_add_atTop_nat 1)
  have htsum : ∀ s : Finset I,
      Tendsto (fun N => ∑ r ∈ s, B j r * Fsum B N r j t) atTop
        (nhds (∑ r ∈ s, B j r * Finf B r j t)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((Fsum_tendsto hn hB a j t).const_mul (B j a)).add ih
  have ht2 : Tendsto (fun N => (if j = t then (1 : ℝ) else 0) + ∑ r : I, B j r * Fsum B N r j t)
      atTop (nhds ((if j = t then (1 : ℝ) else 0) + ∑ r : I, B j r * Finf B r j t)) :=
    tendsto_const_nhds.add (htsum Finset.univ)
  exact tendsto_nhds_unique ht1 (by simpa [heq] using ht2)

/-- The non-backtracking walk matrix `𝒲` and its explicit inverse `M`. -/
def walkW (C : Matrix I I ℝ) (ℓ : ℝ) : Matrix I I ℝ :=
  Matrix.of fun j t => Hinf (nbB C ℓ) j t / √(rho C ℓ j * rho C ℓ t)

def walkM (C : Matrix I I ℝ) (ℓ : ℝ) : Matrix I I ℝ :=
  let B := nbB C ℓ
  Matrix.of fun j k =>
    if j = k then rho C ℓ j * (1 + ∑ r : I, B j r ^ 2 / (1 - B j r ^ 2))
    else -√(rho C ℓ j * rho C ℓ k) * (B j k / (1 - B j k ^ 2))

omit [DecidableEq I] in
theorem rho_ge_one (C : Matrix I I ℝ) (ℓ : ℝ) (j : I) : 1 ≤ rho C ℓ j := by
  unfold rho
  have h1 : 0 ≤ bVal C j / (1 + ℓ ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  nth_rw 1 [← sqrt_one]; exact sqrt_le_sqrt (by linarith)

theorem rho_le_D {C : Matrix I I ℝ} (hs : C.IsSymm) {ℓ : ℝ} (hC : ‖C‖ ≤ ℓ) (j : I) :
    rho C ℓ j ≤ 1 + ℓ ^ 2 / (2 * (1 + ℓ ^ 2)) := by
  unfold rho
  have hrow : bVal C j ≤ ℓ ^ 2 :=
    (row_energy_le hs j).trans (pow_le_pow_left₀ (norm_nonneg C) hC 2)
  have h1 : 1 + bVal C j / (1 + ℓ ^ 2) ≤ (1 + ℓ ^ 2 / (2 * (1 + ℓ ^ 2))) ^ 2 := by
    have hdiv : bVal C j / (1 + ℓ ^ 2) ≤ ℓ ^ 2 / (1 + ℓ ^ 2) :=
      div_le_div_of_nonneg_right hrow (by positivity)
    have hsq : (1 + ℓ ^ 2 / (2 * (1 + ℓ ^ 2))) ^ 2 =
        1 + ℓ ^ 2 / (1 + ℓ ^ 2) + (ℓ ^ 2 / (2 * (1 + ℓ ^ 2))) ^ 2 := by
      have hpos : (1 + ℓ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring
    nlinarith [sq_nonneg (ℓ ^ 2 / (2 * (1 + ℓ ^ 2)))]
  exact (sqrt_le_sqrt h1).trans_eq (sqrt_sq (by positivity))

omit [DecidableEq I] in
theorem nbB_symm {C : Matrix I I ℝ} (hs : C.IsSymm) (ℓ : ℝ) : (nbB C ℓ).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j
  simp [nbB, hs.apply i j, mul_comm]

omit [DecidableEq I] in
theorem nbB_nonneg {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) (ℓ : ℝ) (i j : I) :
    0 ≤ nbB C ℓ i j :=
  div_nonneg (hn i j) (sqrt_nonneg _)

omit [DecidableEq I] in
theorem nbB_diag {C : Matrix I I ℝ} (hd : ∀ i, C i i = 0) (ℓ : ℝ) (i : I) :
    nbB C ℓ i i = 0 := by simp [nbB, hd i]

omit [DecidableEq I] in
theorem nbB_le {C : Matrix I I ℝ} (hn : ∀ i j, 0 ≤ C i j) (ℓ : ℝ) (i j : I) :
    nbB C ℓ i j ≤ C i j := by
  unfold nbB; simp only [Matrix.of_apply]
  have hge : 1 ≤ √(rho C ℓ i * rho C ℓ j) := by
    rw [← sqrt_one]; exact sqrt_le_sqrt (by nlinarith [rho_ge_one C ℓ i, rho_ge_one C ℓ j])
  exact div_le_self (hn i j) hge

theorem nbB_norm_lt_one {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    {ℓ : ℝ} (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) : ‖nbB C ℓ‖ < 1 :=
  ((Levels.op_mono (nbB_symm hs ℓ) (nbB_nonneg hn ℓ) (nbB_le hn ℓ)).trans hC).trans_lt hℓ1

theorem nbB_sq_lt_one {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    {ℓ : ℝ} (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) (j k : I) : nbB C ℓ j k ^ 2 < 1 := by
  have hrow := row_energy_le (nbB_symm hs ℓ) j
  have h1 : nbB C ℓ j k ^ 2 ≤ ∑ r : I, nbB C ℓ j r ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : ‖nbB C ℓ‖ ^ 2 < 1 := by
    have := nbB_norm_lt_one hs hn hC hℓ1
    nlinarith [norm_nonneg (nbB C ℓ)]
  linarith

theorem walkM_mul_walkW {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) :
    walkM C ℓ * walkW C ℓ = 1 := by
  let B := nbB C ℓ
  have hB_sym : B.IsSymm := nbB_symm hs ℓ
  have hB_nn : ∀ a b, 0 ≤ B a b := nbB_nonneg hn ℓ
  have hB_diag : ∀ a, B a a = 0 := nbB_diag hd ℓ
  have hB_lt : ‖B‖ < 1 := nbB_norm_lt_one hs hn hC hℓ1
  have hB_sq (a b : I) : 0 < 1 - B a b ^ 2 := sub_pos.mpr (nbB_sq_lt_one hs hn hC hℓ1 a b)
  have hFinf_solve (r j t : I) :
      Finf B r j t = (Hinf B r t - B j r * Hinf B j t) / (1 - B j r ^ 2) := by
    have h1 := Hinf_eq_Finf_add hB_nn hB_lt r j t
    have h2 := Hinf_eq_Finf_add hB_nn hB_lt j r t
    rw [hB_sym.apply j r] at h1
    rw [eq_div_iff (hB_sq j r).ne']
    linear_combination -h1 + B j r * h2
  have hH_id (j t : I) :
      Hinf B j t * (1 + ∑ r : I, B j r ^ 2 / (1 - B j r ^ 2)) -
      ∑ r : I, (B j r / (1 - B j r ^ 2)) * Hinf B r t = if j = t then 1 else 0 := by
    have h0 := Hinf_eq_delta_add hB_nn hB_lt j t
    have hsum : ∑ r : I, B j r * Finf B r j t =
        (∑ r : I, (B j r / (1 - B j r ^ 2)) * Hinf B r t) -
        Hinf B j t * (∑ r : I, B j r ^ 2 / (1 - B j r ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hFinf_solve r j t]
      field_simp [(hB_sq j r).ne']
    linarith
  ext j t
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hρ_pos (a : I) : 0 < rho C ℓ a := zero_lt_one.trans_le (rho_ge_one C ℓ a)
  have hsplit : ∑ k : I, walkM C ℓ j k * walkW C ℓ k t =
      (√(rho C ℓ j) / √(rho C ℓ t)) *
        (Hinf B j t * (1 + ∑ r : I, B j r ^ 2 / (1 - B j r ^ 2)) -
        ∑ r : I, (B j r / (1 - B j r ^ 2)) * Hinf B r t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag : walkM C ℓ j j * walkW C ℓ j t =
        (√(rho C ℓ j) / √(rho C ℓ t)) * (Hinf B j t * (1 + ∑ r : I, B j r ^ 2 / (1 - B j r ^ 2))) := by
      simp only [walkM, walkW, Matrix.of_apply, ite_true]
      rw [sqrt_mul (hρ_pos j).le]
      have hsq : rho C ℓ j = √(rho C ℓ j) ^ 2 := (sq_sqrt (hρ_pos j).le).symm
      nth_rw 1 [hsq]
      field_simp [(sqrt_pos.mpr (hρ_pos j)).ne', (sqrt_pos.mpr (hρ_pos t)).ne']
      ring
    have hoff : ∑ k ∈ Finset.univ.erase j, walkM C ℓ j k * walkW C ℓ k t =
        -(√(rho C ℓ j) / √(rho C ℓ t)) * ∑ r : I, (B j r / (1 - B j r ^ 2)) * Hinf B r t := by
      have hsum_j : ∑ r : I, (B j r / (1 - B j r ^ 2)) * Hinf B r t =
          ∑ k ∈ Finset.univ.erase j, (B j k / (1 - B j k ^ 2)) * Hinf B k t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hB_diag j, zero_div, zero_mul, zero_add]
      rw [hsum_j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      simp only [walkM, walkW, Matrix.of_apply, ite_eq_right hne]
      rw [sqrt_mul (hρ_pos j).le, sqrt_mul (hρ_pos k).le]
      field_simp [(sqrt_pos.mpr (hρ_pos j)).ne', (sqrt_pos.mpr (hρ_pos k)).ne',
        (sqrt_pos.mpr (hρ_pos t)).ne']
      ring
    rw [hdiag, hoff]; ring
  rw [hsplit, hH_id]
  by_cases hjt : j = t
  · subst hjt; simp [(sqrt_pos.mpr (hρ_pos j)).ne']
  · simp [hjt]

theorem walkM_symm {C : Matrix I I ℝ} (hs : C.IsSymm) (ℓ : ℝ) : (walkM C ℓ).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j
  simp only [walkM, Matrix.of_apply, eq_comm (a := j) (b := i)]
  split_ifs with h
  · subst h; rfl
  · rw [mul_comm (rho C ℓ j), (nbB_symm hs ℓ).apply i j]

theorem walkW_symm {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) :
    (walkW C ℓ).IsSymm := by
  have h1 := walkM_mul_walkW hs hn hd hC hℓ1
  have h2 : (walkW C ℓ)ᵀ * walkM C ℓ = 1 := by
    have := congrArg Matrix.transpose h1
    rwa [transpose_mul, transpose_one, (walkM_symm hs ℓ).eq] at this
  change (walkW C ℓ)ᵀ = walkW C ℓ
  calc (walkW C ℓ)ᵀ = (walkW C ℓ)ᵀ * 1 := (Matrix.mul_one _).symm
    _ = (walkW C ℓ)ᵀ * (walkM C ℓ * walkW C ℓ) := by rw [h1]
    _ = ((walkW C ℓ)ᵀ * walkM C ℓ) * walkW C ℓ := (Matrix.mul_assoc _ _ _).symm
    _ = walkW C ℓ := by rw [h2, Matrix.one_mul]

theorem walkW_diag_ge {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    {ℓ : ℝ} (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) (j : I) :
    1 / rho C ℓ j ≤ walkW C ℓ j j := by
  unfold walkW; simp only [Matrix.of_apply]
  have hρ_pos : 0 < rho C ℓ j := zero_lt_one.trans_le (rho_ge_one C ℓ j)
  rw [sqrt_mul_self hρ_pos.le]
  have h1 : 1 ≤ Hinf (nbB C ℓ) j j := by
    have h0 : Hsum (nbB C ℓ) 1 j j = 1 := by simp [Hsum, Hstep]
    rw [← h0]
    exact Hsum_le_Hinf (nbB_nonneg hn ℓ) (nbB_norm_lt_one hs hn hC hℓ1) 1 j j
  exact div_le_div_of_nonneg_right h1 hρ_pos.le

omit [Fintype I] in
/-- One-step recursion for `cofSub` via `cofactor_symm` + `cofactor_off_eq_sum`. -/
theorem cofSub_step {C : Matrix I I ℝ} (hs : C.IsSymm)
    {S : Finset I} {j k : I} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) :
    cofSub C S j k =
      C k j * permSub C ((S.erase k).erase j) +
      ∑ r ∈ (S.erase k).erase j, C k r * cofSub C (S.erase k) j r := by
  simp only [cofSub, hj, hk, and_self, dite_true]
  let V : Matrix ↥S ↥S ℝ := (1 + C).submatrix Subtype.val Subtype.val
  have hV_sym : V.IsSymm := by
    apply Matrix.IsSymm.ext; intro a b
    simp [V, Matrix.one_apply, hs.apply a.val b.val, eq_comm (a := a.val) (b := b.val)]
  rw [cofactor_symm hV_sym]
  let j' : {x : ↥S // x ≠ ⟨k, hk⟩} := ⟨⟨j, hj⟩, fun e => hjk (congrArg Subtype.val e)⟩
  rw [cofactor_off_eq_sum V ⟨k, hk⟩ j']
  -- Reindex sum over {x : ↥S // x ≠ ⟨k, hk⟩} to S.erase k
  let e : {x : ↥S // x ≠ ⟨k, hk⟩} ≃ ↥(S.erase k) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h => x.property (Subtype.ext h), x.val.property⟩⟩
      invFun := fun y => ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩,
        fun h => (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hVsub : V.submatrix (Subtype.val : {x : ↥S // x ≠ ⟨k, hk⟩} → ↥S) Subtype.val =
      ((1 + C).submatrix (Subtype.val : ↥(S.erase k) → I) Subtype.val).submatrix e e := rfl
  have hcof_eq (x y : {x : ↥S // x ≠ ⟨k, hk⟩}) :
      Minors.cofactor (V.submatrix (Subtype.val : {x : ↥S // x ≠ ⟨k, hk⟩} → ↥S) Subtype.val) x y =
      Minors.cofactor ((1 + C).submatrix (Subtype.val : ↥(S.erase k) → I) Subtype.val) (e x) (e y) := by
    rw [hVsub, Minors.cofactor, Minors.cofactor]
    refine Finset.sum_bij (fun g _ => e.permCongr g) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.permCongr.injective h)
      (fun g _ => ⟨e.symm.permCongr g, Finset.mem_univ _, by ext z; simp⟩)
      (fun g _ => ?_)
    have hiff : g x = y ↔ (e.permCongr g) (e x) = e y := by simp
    by_cases h : g x = y
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Minors.mass, Minors.mass]
      refine Finset.prod_bij (fun r _ => e r)
        (fun r hr => Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h' => e.injective h')
        (fun r hr => ⟨e.symm r, Finset.mem_erase.mpr ⟨fun h' =>
          (Finset.mem_erase.mp hr).1 (by rw [← h', e.apply_symm_apply]), Finset.mem_univ _⟩, e.apply_symm_apply r⟩)
        (fun r _ => by simp)
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have hsum_reindex :
      ∑ r : {x : ↥S // x ≠ ⟨k, hk⟩}, V r.val ⟨k, hk⟩ *
        Minors.cofactor (V.submatrix Subtype.val Subtype.val) r j' =
      ∑ r ∈ S.erase k, C k r *
        (if hr : r ∈ S.erase k then
          Minors.cofactor ((1 + C).submatrix (Subtype.val : ↥(S.erase k) → I) Subtype.val)
            ⟨r, hr⟩ ⟨j, Finset.mem_erase.mpr ⟨hjk, hj⟩⟩
        else 0) := by
    refine Finset.sum_bij (fun r _ => r.val.val)
      (fun r _ => Finset.mem_erase.mpr ⟨fun h => r.property (Subtype.ext h), r.val.property⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun r hr => ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _, rfl⟩)
      (fun r _ => ?_)
    have hne : r.val.val ≠ k := fun h => r.property (Subtype.ext h)
    have hVrk : V r.val ⟨k, hk⟩ = C k r.val.val := by
      simp [V, hne, ← hs.apply r.val.val k]
    have hmem : r.val.val ∈ S.erase k := Finset.mem_erase.mpr ⟨hne, r.val.property⟩
    rw [hVrk, hcof_eq r j']
    simp only [hmem, dite_true]
    rfl
  rw [hsum_reindex]
  have hj_Sk : j ∈ S.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
  rw [← Finset.add_sum_erase _ _ hj_Sk]
  congr 1
  · simp only [hj_Sk, dite_true]
    congr 1
    rw [cofactor_diag_eq_sub]
    have hsub := permSub_erase_equiv C hj_Sk
    rw [sub_one_add]
    exact hsub
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr_Sk : r ∈ S.erase k := Finset.mem_of_mem_erase hr
    simp only [hj_Sk, hr_Sk, and_self, dite_true]
    congr 1
    have hSym : ((1 + C).submatrix (Subtype.val : ↥(S.erase k) → I) Subtype.val).IsSymm := by
      apply Matrix.IsSymm.ext; intro a b
      simp [Matrix.one_apply, hs.apply a.val b.val, eq_comm (a := a.val) (b := b.val)]
    exact cofactor_symm hSym ⟨r, hr_Sk⟩ ⟨j, hj_Sk⟩

/-- Core induction bounding `cofSub` by finite non-backtracking walk sums `Fsum`. -/
theorem cofSub_le_Fsum {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) :
    ∀ n : ℕ, ∀ P : List I, P.Nodup →
      let S := Finset.univ \ P.toFinset
      S.card = n →
      ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ prev : I, prev ∉ S →
        (∏ v ∈ P.toFinset, rho C ℓ v) * cofSub C S j k ≤
          (√(rho C ℓ k * rho C ℓ j))⁻¹ * Fsum (nbB C ℓ) (n + 1) k prev j * permSub C Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hnd S hcard j hj k hk hjk prev hprev
    have hB_nn : ∀ a b, 0 ≤ nbB C ℓ a b := nbB_nonneg hn ℓ
    have hρ_pos (a : I) : 0 < rho C ℓ a := zero_lt_one.trans_le (rho_ge_one C ℓ a)
    have hperm_pos : 0 < permSub C Finset.univ := permSub_pos hn hd _
    have hk_notP : k ∉ P := fun h => (Finset.mem_sdiff.mp hk).2 (List.mem_toFinset.mpr h)
    have hj_notP : j ∉ P := fun h => (Finset.mem_sdiff.mp hj).2 (List.mem_toFinset.mpr h)
    rw [cofSub_step hs hj hk hjk, mul_add, Finset.mul_sum]
    -- Term 1: r = j
    have hterm1 :
        (∏ v ∈ P.toFinset, rho C ℓ v) * (C k j * permSub C ((S.erase k).erase j)) ≤
        (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j) *
          permSub C Finset.univ := by
      have hnd_kj : (k :: j :: P).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hjk.symm, hk_notP],
          List.nodup_cons.mpr ⟨hj_notP, hnd⟩⟩
      have hpath := permSub_path_lower hs hn hd hℓ0 hC hℓ1 hnd_kj
      have hS_eq : Finset.univ \ (k :: j :: P).toFinset = (S.erase k).erase j := by
        ext x; simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          List.toFinset_cons, Finset.mem_insert]; tauto
      have hprod_eq : ∏ v ∈ (k :: j :: P).toFinset, rho C ℓ v =
          rho C ℓ k * (rho C ℓ j * ∏ v ∈ P.toFinset, rho C ℓ v) := by
        rw [List.toFinset_cons, Finset.prod_insert (by simp [hjk.symm, hk_notP]),
          List.toFinset_cons, Finset.prod_insert (by simp [hj_notP])]
      rw [hS_eq, hprod_eq] at hpath
      have hfac : C k j / (rho C ℓ k * rho C ℓ j) =
          (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j) := by
        simp only [nbB, Matrix.of_apply, Fstep, ite_true, mul_one]
        have hsq : √(rho C ℓ k * rho C ℓ j) ^ 2 = rho C ℓ k * rho C ℓ j :=
          sq_sqrt (mul_nonneg (hρ_pos k).le (hρ_pos j).le)
        nth_rw 1 [← hsq]
        field_simp [(sqrt_pos.mpr (mul_pos (hρ_pos k) (hρ_pos j))).ne']
      have hmul := mul_le_mul_of_nonneg_left hpath
        (div_nonneg (hn k j) (mul_nonneg (hρ_pos k).le (hρ_pos j).le))
      have hlhs : C k j / (rho C ℓ k * rho C ℓ j) *
          (rho C ℓ k * (rho C ℓ j * ∏ v ∈ P.toFinset, rho C ℓ v) * permSub C ((S.erase k).erase j)) =
          (∏ v ∈ P.toFinset, rho C ℓ v) * (C k j * permSub C ((S.erase k).erase j)) := by
        field_simp [(hρ_pos k).ne', (hρ_pos j).ne']
      rw [hlhs, hfac] at hmul
      exact hmul
    -- Term 2: r ∈ (S.erase k).erase j
    have hcard_pos : 0 < n := by
      rw [← hcard]; exact Finset.card_pos.mpr ⟨k, hk⟩
    have hS'_card : (S.erase k).card = n - 1 := by
      have := Finset.card_erase_of_mem hk; omega
    have hterm2 :
        ∑ r ∈ (S.erase k).erase j, (∏ v ∈ P.toFinset, rho C ℓ v) * (C k r * cofSub C (S.erase k) j r) ≤
        (√(rho C ℓ k * rho C ℓ j))⁻¹ *
          (∑ r ∈ (S.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j) *
          permSub C Finset.univ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hr_Sk : r ∈ S.erase k := Finset.mem_of_mem_erase hr
      have hj_Sk : j ∈ S.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
      have hnd_k : (k :: P).Nodup := List.nodup_cons.mpr ⟨hk_notP, hnd⟩
      have hS'_eq : Finset.univ \ (k :: P).toFinset = S.erase k := by
        ext x; simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          List.toFinset_cons, Finset.mem_insert]; tauto
      have hih_r := ih (n - 1) (by omega) (k :: P) hnd_k
      dsimp only at hih_r
      rw [hS'_eq] at hih_r
      have hrec := hih_r hS'_card j hj_Sk r hr_Sk hrj.symm k (Finset.notMem_erase k S)
      have hn_eq : n - 1 + 1 = n := by omega
      rw [hn_eq, List.toFinset_cons, Finset.prod_insert (by simp [hk_notP])] at hrec
      have hmul := mul_le_mul_of_nonneg_left hrec (div_nonneg (hn k r) (hρ_pos k).le)
      have hlhs : C k r / rho C ℓ k * (rho C ℓ k * (∏ v ∈ P.toFinset, rho C ℓ v) * cofSub C (S.erase k) j r) =
          (∏ v ∈ P.toFinset, rho C ℓ v) * (C k r * cofSub C (S.erase k) j r) := by
        field_simp [(hρ_pos k).ne']
      have hrhs : C k r / rho C ℓ k *
          ((√(rho C ℓ r * rho C ℓ j))⁻¹ * Fsum (nbB C ℓ) n r k j * permSub C Finset.univ) =
          (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k r * Fsum (nbB C ℓ) n r k j) *
            permSub C Finset.univ := by
        simp only [nbB, Matrix.of_apply]
        rw [sqrt_mul (hρ_pos r).le, sqrt_mul (hρ_pos k).le, sqrt_mul (hρ_pos k).le]
        have hsqk : rho C ℓ k = √(rho C ℓ k) ^ 2 := (sq_sqrt (hρ_pos k).le).symm
        nth_rw 1 [hsqk]
        field_simp [(sqrt_pos.mpr (hρ_pos k)).ne', (sqrt_pos.mpr (hρ_pos r)).ne',
          (sqrt_pos.mpr (hρ_pos j)).ne']
      rw [hlhs, hrhs] at hmul
      exact hmul
    -- Combine Term 1 + Term 2 ≤ Fsum (n + 1)
    have hcomb : nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j +
        ∑ r ∈ (S.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j ≤
        Fsum (nbB C ℓ) (n + 1) k prev j := by
      have hj_le : Fstep (nbB C ℓ) 0 j k j ≤ Fsum (nbB C ℓ) n j k j := by
        unfold Fsum
        exact Finset.single_le_sum (fun m _ => Fstep_nonneg hB_nn m j k j)
          (Finset.mem_range.mpr hcard_pos)
      have h1 : nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j +
          ∑ r ∈ (S.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j ≤
          ∑ r ∈ S.erase k, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j := by
        have hj_Sk : j ∈ S.erase k := Finset.mem_erase.mpr ⟨hjk, hj⟩
        rw [← Finset.add_sum_erase _ _ hj_Sk]
        exact add_le_add (mul_le_mul_of_nonneg_left hj_le (hB_nn k j)) le_rfl
      have hsub : S.erase k ⊆ Finset.univ.erase prev := fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => hprev (h ▸ Finset.mem_of_mem_erase hr), Finset.mem_univ _⟩
      have h2 : ∑ r ∈ S.erase k, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j ≤
          ∑ r ∈ Finset.univ.erase prev, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ =>
          mul_nonneg (hB_nn k r) (Finset.sum_nonneg fun m _ => Fstep_nonneg hB_nn m r k j)
      have h3 : ∑ r ∈ Finset.univ.erase prev, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j =
          ∑ m ∈ Finset.range n, Fstep (nbB C ℓ) (m + 1) k prev j := by
        unfold Fsum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rfl
      have h4 : ∑ m ∈ Finset.range n, Fstep (nbB C ℓ) (m + 1) k prev j ≤
          Fsum (nbB C ℓ) (n + 1) k prev j := by
        rw [Fsum, Finset.sum_range_succ']
        linarith [Fstep_nonneg hB_nn 0 k prev j]
      linarith
    have hmul_comb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sqrt_nonneg (rho C ℓ k * rho C ℓ j)))) hperm_pos.le
    linarith [hterm1, hterm2,
      show (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j) * permSub C Finset.univ +
          (√(rho C ℓ k * rho C ℓ j))⁻¹ * (∑ r ∈ (S.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j) *
            permSub C Finset.univ =
        (√(rho C ℓ k * rho C ℓ j))⁻¹ *
          (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j +
            ∑ r ∈ (S.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) n r k j) *
          permSub C Finset.univ by ring]

/-- Off-diagonal cofactor bound: `cofactor (1 + C) j k ≤ walkW C ℓ j k * (1 + C).permanent`. -/
theorem cofactor_off_le_walkW {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1)
    {j k : I} (hjk : j ≠ k) :
    Minors.cofactor (1 + C) j k ≤ walkW C ℓ j k * (1 + C).permanent := by
  have hB_nn : ∀ a b, 0 ≤ nbB C ℓ a b := nbB_nonneg hn ℓ
  have hB_lt : ‖nbB C ℓ‖ < 1 := nbB_norm_lt_one hs hn hC hℓ1
  have hρ_pos (a : I) : 0 < rho C ℓ a := zero_lt_one.trans_le (rho_ge_one C ℓ a)
  have hperm_eq : permSub C Finset.univ = (1 + C).permanent := permSub_univ C
  have hperm_pos : 0 < permSub C Finset.univ := permSub_pos hn hd _
  -- Identify cofactor (1 + C) j k with cofSub C univ j k
  have hcof_univ : Minors.cofactor (1 + C) j k = cofSub C Finset.univ j k := by
    simp only [cofSub, Finset.mem_univ, and_self, dite_true]
    let e : ↥(Finset.univ : Finset I) ≃ I :=
      ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Minors.cofactor, Minors.cofactor]
    symm
    refine Finset.sum_bij (fun g _ => e.permCongr g) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.permCongr.injective h)
      (fun g _ => ⟨e.symm.permCongr g, Finset.mem_univ _, by ext x; simp⟩)
      (fun g _ => ?_)
    have hiff : g ⟨j, Finset.mem_univ j⟩ = ⟨k, Finset.mem_univ k⟩ ↔ (e.permCongr g) j = k := by
      simp [e, Subtype.ext_iff]
    by_cases h : g ⟨j, Finset.mem_univ j⟩ = ⟨k, Finset.mem_univ k⟩
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Minors.mass, Minors.mass]
      refine Finset.prod_bij (fun r _ => e r)
        (fun r hr => Finset.mem_erase.mpr ⟨e.injective.ne (Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h' => e.injective h')
        (fun r hr => ⟨e.symm r, Finset.mem_erase.mpr ⟨fun h' =>
          (Finset.mem_erase.mp hr).1 (by have h1 := congrArg Subtype.val h'; simpa [e] using h1),
          Finset.mem_univ _⟩, e.apply_symm_apply r⟩)
        (fun r _ => by simp [e])
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  rw [hcof_univ, cofSub_step hs (Finset.mem_univ j) (Finset.mem_univ k) hjk]
  -- Term 1 (r = j)
  have hterm1 : C k j * permSub C ((Finset.univ.erase k).erase j) ≤
      (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j) *
        permSub C Finset.univ := by
    have hnd : ([k, j] : List I).Nodup := by simp [hjk.symm]
    have hpath := permSub_path_lower hs hn hd hℓ0 hC hℓ1 hnd
    have hS : Finset.univ \ ([k, j] : List I).toFinset = (Finset.univ.erase k).erase j := by
      ext x; simp; tauto
    have hpr : ∏ v ∈ ([k, j] : List I).toFinset, rho C ℓ v = rho C ℓ k * rho C ℓ j := by
      simp [hjk.symm]
    rw [hS, hpr] at hpath
    have hmul := mul_le_mul_of_nonneg_left hpath
      (div_nonneg (hn k j) (mul_nonneg (hρ_pos k).le (hρ_pos j).le))
    have hlhs : C k j / (rho C ℓ k * rho C ℓ j) *
        (rho C ℓ k * rho C ℓ j * permSub C ((Finset.univ.erase k).erase j)) =
        C k j * permSub C ((Finset.univ.erase k).erase j) := by
      field_simp [(hρ_pos k).ne', (hρ_pos j).ne']
    have hfac : C k j / (rho C ℓ k * rho C ℓ j) =
        (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j) := by
      simp only [nbB, Matrix.of_apply, Fstep, ite_true, mul_one]
      have hsq : √(rho C ℓ k * rho C ℓ j) ^ 2 = rho C ℓ k * rho C ℓ j :=
        sq_sqrt (mul_nonneg (hρ_pos k).le (hρ_pos j).le)
      nth_rw 1 [← hsq]
      field_simp [(sqrt_pos.mpr (mul_pos (hρ_pos k) (hρ_pos j))).ne']
    rw [hlhs, hfac] at hmul; exact hmul
  -- Term 2 (r ∈ (univ.erase k).erase j) using cofSub_le_Fsum with P = [k], prev = k
  let m := (Finset.univ.erase k).card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
  have hterm2 : ∑ r ∈ (Finset.univ.erase k).erase j, C k r * cofSub C (Finset.univ.erase k) j r ≤
      (√(rho C ℓ k * rho C ℓ j))⁻¹ *
        (∑ r ∈ (Finset.univ.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j) *
        permSub C Finset.univ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hr_Sk : r ∈ Finset.univ.erase k := Finset.mem_of_mem_erase hr
    have hj_Sk : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
    have hSk_eq : Finset.univ \ ([k] : List I).toFinset = Finset.univ.erase k := by
      ext x; simp
    have hrec := cofSub_le_Fsum hs hn hd hℓ0 hC hℓ1 m [k] (by simp)
    dsimp only at hrec
    rw [hSk_eq] at hrec
    have hrec' := hrec rfl j hj_Sk r hr_Sk hrj.symm k (Finset.notMem_erase k Finset.univ)
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.prod_insert (Finset.notMem_empty k),
      Finset.prod_empty, mul_one] at hrec'
    have hmul := mul_le_mul_of_nonneg_left hrec' (div_nonneg (hn k r) (hρ_pos k).le)
    have hlhs : C k r / rho C ℓ k * (rho C ℓ k * cofSub C (Finset.univ.erase k) j r) =
        C k r * cofSub C (Finset.univ.erase k) j r := by field_simp [(hρ_pos k).ne']
    have hrhs : C k r / rho C ℓ k *
        ((√(rho C ℓ r * rho C ℓ j))⁻¹ * Fsum (nbB C ℓ) (m + 1) r k j * permSub C Finset.univ) =
        (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j) *
          permSub C Finset.univ := by
      simp only [nbB, Matrix.of_apply]
      rw [sqrt_mul (hρ_pos r).le, sqrt_mul (hρ_pos k).le, sqrt_mul (hρ_pos k).le]
      have hsqk : rho C ℓ k = √(rho C ℓ k) ^ 2 := (sq_sqrt (hρ_pos k).le).symm
      nth_rw 1 [hsqk]
      field_simp [(sqrt_pos.mpr (hρ_pos k)).ne', (sqrt_pos.mpr (hρ_pos r)).ne',
        (sqrt_pos.mpr (hρ_pos j)).ne']
    rw [hlhs, hrhs] at hmul; exact hmul
  have hcomb : nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j +
      ∑ r ∈ (Finset.univ.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j ≤
      Hinf (nbB C ℓ) k j := by
    have hj_le : Fstep (nbB C ℓ) 0 j k j ≤ Fsum (nbB C ℓ) (m + 1) j k j :=
      Finset.single_le_sum (fun t _ => Fstep_nonneg hB_nn t j k j)
        (Finset.mem_range.mpr (Nat.succ_pos m))
    have h1 : nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j +
        ∑ r ∈ (Finset.univ.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j ≤
        ∑ r ∈ Finset.univ.erase k, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
      exact add_le_add (mul_le_mul_of_nonneg_left hj_le (hB_nn k j)) le_rfl
    have h2 : ∑ r ∈ Finset.univ.erase k, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j ≤
        ∑ r : I, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ =>
        mul_nonneg (hB_nn k r) (Finset.sum_nonneg fun t _ => Fstep_nonneg hB_nn t r k j)
    have h3 : ∑ r : I, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j =
        ∑ t ∈ Finset.range (m + 1), Hstep (nbB C ℓ) (t + 1) k j := by
      unfold Fsum; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; rfl
    have h4 : ∑ t ∈ Finset.range (m + 1), Hstep (nbB C ℓ) (t + 1) k j ≤
        Hsum (nbB C ℓ) (m + 2) k j := by
      have heq := Finset.sum_range_succ' (fun t => Hstep (nbB C ℓ) t k j) (m + 1)
      dsimp only [Hsum]
      linarith [Hstep_nonneg hB_nn 0 k j]
    exact (h1.trans h2).trans (h3.trans_le (h4.trans (Hsum_le_Hinf hB_nn hB_lt (m + 2) k j)))
  have hW_sym : walkW C ℓ j k = walkW C ℓ k j := (walkW_symm hs hn hd hC hℓ1).apply k j
  rw [hW_sym, ← hperm_eq]
  have hW_def : walkW C ℓ k j = (√(rho C ℓ k * rho C ℓ j))⁻¹ * Hinf (nbB C ℓ) k j := by
    unfold walkW; simp only [Matrix.of_apply]; rw [div_eq_inv_mul]
  rw [hW_def]
  have hmul_c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sqrt_nonneg (rho C ℓ k * rho C ℓ j)))) hperm_pos.le
  linarith [hterm1, hterm2,
    show (√(rho C ℓ k * rho C ℓ j))⁻¹ * (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j) * permSub C Finset.univ +
        (√(rho C ℓ k * rho C ℓ j))⁻¹ *
          (∑ r ∈ (Finset.univ.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j) *
          permSub C Finset.univ =
      (√(rho C ℓ k * rho C ℓ j))⁻¹ *
        (nbB C ℓ k j * Fstep (nbB C ℓ) 0 j k j +
          ∑ r ∈ (Finset.univ.erase k).erase j, nbB C ℓ k r * Fsum (nbB C ℓ) (m + 1) r k j) *
        permSub C Finset.univ by ring]

/-- Diagonal cofactor slack: `cofactor (1 + C) j j ≤ (walkW C ℓ j j - σ * bVal C j) * (1 + C).permanent`. -/
theorem cofactor_diag_slack {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1) (j : I) :
    let Pi_ := 1 + ℓ ^ 2
    let D := 1 + ℓ ^ 2 / (2 * Pi_)
    let σ := 1 / (Pi_ * (1 + D) * D ^ 2)
    Minors.cofactor (1 + C) j j ≤ (walkW C ℓ j j - σ * bVal C j) * (1 + C).permanent := by
  intro Pi_ D σ
  have hρ1 : 1 ≤ rho C ℓ j := rho_ge_one C ℓ j
  have hρD : rho C ℓ j ≤ D := rho_le_D hs hC j
  have hρ_pos : 0 < rho C ℓ j := zero_lt_one.trans_le hρ1
  have hPi_pos : 0 < Pi_ := by positivity
  have hD_pos : 0 < D := by positivity
  have hlow := permSub_erase_lower hs hn hd hℓ0 hC hℓ1 (Finset.mem_univ j)
  have hsum_eq : ∑ u ∈ Finset.univ.erase j, C j u ^ 2 = bVal C j := by
    unfold bVal
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hd j, zero_pow (by norm_num), zero_add]
  rw [hsum_eq, permSub_univ] at hlow
  have hrho2 : 1 + bVal C j / Pi_ = rho C ℓ j ^ 2 := by
    dsimp only [Pi_, rho]
    exact (sq_sqrt (add_nonneg zero_le_one
      (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))).symm
  rw [hrho2] at hlow
  have hdiag_eq : Minors.cofactor (1 + C) j j = permSub C (Finset.univ.erase j) := by
    rw [cofactor_diag_eq_sub]
    let e : {x : I // x ≠ j} ≃ ↥(Finset.univ.erase j) :=
      { toFun := fun x => ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
        invFun := fun y => ⟨y.val, (Finset.mem_erase.mp y.property).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact permanent_submatrix_equiv ((1 + C).submatrix (Subtype.val : ↥(Finset.univ.erase j) → I) Subtype.val) e
  have hK_le : Minors.cofactor (1 + C) j j ≤ (1 / rho C ℓ j ^ 2) * (1 + C).permanent := by
    rw [hdiag_eq, one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hρ_pos), mul_comm]
    exact hlow
  have hW_ge := walkW_diag_ge hs hn hC hℓ1 j
  have hslack : σ * bVal C j ≤ 1 / rho C ℓ j - 1 / rho C ℓ j ^ 2 := by
    have hdiff : 1 / rho C ℓ j - 1 / rho C ℓ j ^ 2 = (rho C ℓ j - 1) / rho C ℓ j ^ 2 := by
      field_simp [hρ_pos.ne']
    have hnum : bVal C j / (Pi_ * (1 + D)) ≤ rho C ℓ j - 1 := by
      have hsq_id : (rho C ℓ j - 1) * (rho C ℓ j + 1) = bVal C j / Pi_ := by
        linarith [hrho2]
      have hdiv_le : bVal C j / (Pi_ * (1 + D)) ≤ (bVal C j / Pi_) / (rho C ℓ j + 1) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_pos hPi_pos (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hPi_pos.le)
      have heq : (bVal C j / Pi_) / (rho C ℓ j + 1) = rho C ℓ j - 1 := by
        rw [← hsq_id, mul_div_cancel_right₀ _ (by linarith)]
      linarith
    have hden_le : rho C ℓ j ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hρ_pos.le hρD 2
    rw [hdiff]
    calc σ * bVal C j = (bVal C j / (Pi_ * (1 + D))) / D ^ 2 := by
            dsimp only [σ]; field_simp [hPi_pos.ne', (show 1 + D ≠ 0 by linarith), hD_pos.ne']
      _ ≤ (rho C ℓ j - 1) / D ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg D)
      _ ≤ (rho C ℓ j - 1) / rho C ℓ j ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hρ_pos) hden_le
  have hperm_nn : 0 ≤ (1 + C).permanent := by
    rw [← permSub_univ]; exact (permSub_pos hn hd _).le
  have hcoeff : 1 / rho C ℓ j ^ 2 ≤ walkW C ℓ j j - σ * bVal C j := by linarith
  exact hK_le.trans (mul_le_mul_of_nonneg_right hcoeff hperm_nn)

/-- Quadratic form lower bound: `I - C + g * diag(b) ⪯ walkM C ℓ`. -/
theorem walkM_quad_ge {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ z : ℝ} (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1)
    (hz : ∀ j k, C j k ≤ z) (hz0 : 0 ≤ z) (v : I → ℝ) :
    let Pi_ := 1 + ℓ ^ 2
    let D := 1 + ℓ ^ 2 / (2 * Pi_)
    let g := 1 / (Pi_ * (1 + D)) + 1 / (D + z)
    v ⬝ᵥ ((1 - C + Matrix.diagonal (fun j => g * bVal C j)) *ᵥ v) ≤
      v ⬝ᵥ (walkM C ℓ *ᵥ v) := by
  intro Pi_ D g
  let B := nbB C ℓ
  have hρ1 (a : I) : 1 ≤ rho C ℓ a := rho_ge_one C ℓ a
  have hρD (a : I) : rho C ℓ a ≤ D := rho_le_D hs hC a
  have hρ_pos (a : I) : 0 < rho C ℓ a := zero_lt_one.trans_le (hρ1 a)
  have hPi_pos : 0 < Pi_ := by positivity
  have hD_pos : 0 < D := by positivity
  have hB_sq (a b : I) : 0 < 1 - B a b ^ 2 := sub_pos.mpr (nbB_sq_lt_one hs hn hC hℓ1 a b)
  -- Express v^T (walkM - (diag(rho) - C)) v as (1/2) ∑_{j, k} block_{jk}(v_j, v_k)
  have hdiff_quad :
      v ⬝ᵥ (walkM C ℓ *ᵥ v) - v ⬝ᵥ ((Matrix.diagonal (rho C ℓ) - C) *ᵥ v) =
      (1 / 2) * ∑ j : I, ∑ k : I,
        (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
          (rho C ℓ j * v j ^ 2 - 2 * C j k * v j * v k + rho C ℓ k * v k ^ 2) := by
    have hden (j k : I) : rho C ℓ j * rho C ℓ k * (1 - B j k ^ 2) =
        rho C ℓ j * rho C ℓ k - C j k ^ 2 := by
      simp only [B, nbB, Matrix.of_apply, div_pow,
        sq_sqrt (mul_nonneg (hρ_pos j).le (hρ_pos k).le)]
      field_simp [(hρ_pos j).ne', (hρ_pos k).ne']
    have hden_pos (j k : I) : 0 < rho C ℓ j * rho C ℓ k - C j k ^ 2 := by
      rw [← hden j k]; exact mul_pos (mul_pos (hρ_pos j) (hρ_pos k)) (hB_sq j k)
    have hdiag_term (j k : I) :
        rho C ℓ j * (B j k ^ 2 / (1 - B j k ^ 2)) =
        C j k ^ 2 * rho C ℓ j / (rho C ℓ j * rho C ℓ k - C j k ^ 2) := by
      rw [← hden j k]
      simp only [B, nbB, Matrix.of_apply, div_pow,
        sq_sqrt (mul_nonneg (hρ_pos j).le (hρ_pos k).le)]
      field_simp [(hρ_pos j).ne', (hρ_pos k).ne', (hB_sq j k).ne']
    have hoff_term (j k : I) :
        √(rho C ℓ j * rho C ℓ k) * (B j k / (1 - B j k ^ 2)) - C j k =
        C j k ^ 3 / (rho C ℓ j * rho C ℓ k - C j k ^ 2) := by
      rw [← hden j k]
      simp only [B, nbB, Matrix.of_apply, div_pow,
        sq_sqrt (mul_nonneg (hρ_pos j).le (hρ_pos k).le)]
      have hsq : √(rho C ℓ j * rho C ℓ k) ≠ 0 := (sqrt_pos.mpr (mul_pos (hρ_pos j) (hρ_pos k))).ne'
      field_simp [hsq, (hρ_pos j).ne', (hρ_pos k).ne', (hB_sq j k).ne', (hden_pos j k).ne']
      ring
    -- Expand LHS directly
    have hlhs : v ⬝ᵥ (walkM C ℓ *ᵥ v) - v ⬝ᵥ ((Matrix.diagonal (rho C ℓ) - C) *ᵥ v) =
        ∑ j : I, ∑ k : I,
          (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
            (rho C ℓ j * v j ^ 2 - C j k * v j * v k) := by
      rw [sub_mulVec, dotProduct_sub]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      have hdiag_v : ∀ j : I, v j * ∑ k : I, Matrix.diagonal (rho C ℓ) j k * v k =
          rho C ℓ j * v j ^ 2 := fun j => by
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hsub_j (j : I) :
          (∑ k : I, v j * (walkM C ℓ j k * v k)) -
            (v j * ∑ k : I, Matrix.diagonal (rho C ℓ) j k * v k - ∑ k : I, v j * (C j k * v k)) =
          ∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
            (rho C ℓ j * v j ^ 2 - C j k * v j * v k) := by
        rw [hdiag_v j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hMjj : v j * (walkM C ℓ j j * v j) =
            rho C ℓ j * v j ^ 2 +
            ∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (rho C ℓ j * v j ^ 2) := by
          simp only [walkM, Matrix.of_apply, ite_true]
          rw [mul_add, mul_one, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun k _ => ?_
            have h1 := hdiag_term j k
            change v j * (rho C ℓ j * (B j k ^ 2 / (1 - B j k ^ 2)) * v j) = _
            rw [h1]; ring
        have hC_erase : ∑ k : I, v j * (C j k * v k) = ∑ k ∈ Finset.univ.erase j, v j * (C j k * v k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hd j, zero_mul, mul_zero, zero_add]
        have hM_off : (∑ k ∈ Finset.univ.erase j, v j * (walkM C ℓ j k * v k)) +
            ∑ k ∈ Finset.univ.erase j, v j * (C j k * v k) =
            -∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (C j k * v j * v k) := by
          rw [← Finset.sum_add_distrib]
          have hrhs_er : ∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (C j k * v j * v k) =
              ∑ k ∈ Finset.univ.erase j, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (C j k * v j * v k) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hd j]; simp
          rw [hrhs_er, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp only [walkM, Matrix.of_apply, ite_eq_right hne]
          have h1 := hoff_term j k
          have h2 : v j * (-√(rho C ℓ j * rho C ℓ k) * (B j k / (1 - B j k ^ 2)) * v k) +
              v j * (C j k * v k) =
              -(√(rho C ℓ j * rho C ℓ k) * (B j k / (1 - B j k ^ 2)) - C j k) * v j * v k := by ring
          rw [h2, h1]; ring
        rw [hMjj, hC_erase]
        have hsplit_sub : ∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
              (rho C ℓ j * v j ^ 2 - C j k * v j * v k) =
            (∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (rho C ℓ j * v j ^ 2)) -
            (∑ k : I, (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (C j k * v j * v k)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
        linarith
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hsub_j j, Finset.mul_sum]
    rw [hlhs]
    -- Symmetrize the double sum over (j, k)
    have hswap : ∑ j : I, ∑ k : I,
          (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (rho C ℓ j * v j ^ 2 - C j k * v j * v k) =
        ∑ j : I, ∑ k : I,
          (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (rho C ℓ k * v k ^ 2 - C j k * v j * v k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hs.apply j k, mul_comm (rho C ℓ k) (rho C ℓ j)]; ring
    have hadd : 2 * ∑ j : I, ∑ k : I,
          (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) * (rho C ℓ j * v j ^ 2 - C j k * v j * v k) =
        ∑ j : I, ∑ k : I,
          (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
            (rho C ℓ j * v j ^ 2 - 2 * C j k * v j * v k + rho C ℓ k * v k ^ 2) := by
      rw [two_mul]
      nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  -- Bound each 2x2 edge block from below by (D + z)⁻¹ * C j k ^ 2 * (v j ^ 2 + v k ^ 2)
  have hblock_ge (j k : I) :
      (1 / (D + z)) * C j k ^ 2 * (v j ^ 2 + v k ^ 2) ≤
      (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
        (rho C ℓ j * v j ^ 2 - 2 * C j k * v j * v k + rho C ℓ k * v k ^ 2) := by
    rcases (hn j k).eq_or_lt with hc0 | hc_pos
    · simp [← hc0]
    have hden_pos : 0 < rho C ℓ j * rho C ℓ k - C j k ^ 2 := by
      have h1 : rho C ℓ j * rho C ℓ k * (1 - B j k ^ 2) = rho C ℓ j * rho C ℓ k - C j k ^ 2 := by
        simp only [B, nbB, Matrix.of_apply, div_pow,
          sq_sqrt (mul_nonneg (hρ_pos j).le (hρ_pos k).le)]
        field_simp [(hρ_pos j).ne', (hρ_pos k).ne']
      rw [← h1]; exact mul_pos (mul_pos (hρ_pos j) (hρ_pos k)) (hB_sq j k)
    have hDz_pos : 0 < D + z := by linarith
    have h2x2 : (rho C ℓ j * rho C ℓ k - C j k ^ 2) * (v j ^ 2 + v k ^ 2) ≤
        (D + z) * (rho C ℓ j * v j ^ 2 - 2 * C j k * v j * v k + rho C ℓ k * v k ^ 2) := by
      let r1 := rho C ℓ j
      let r2 := rho C ℓ k
      let c := C j k
      let Δ := r1 * r2 - c ^ 2
      let A := (D + z) * r1 - Δ
      let B' := (D + z) * r2 - Δ
      have hA_pos : 0 < A := by
        dsimp only [A, Δ, r1, r2, c]
        have hcsq : 0 < C j k ^ 2 := sq_pos_of_pos hc_pos
        nlinarith [hρ_pos j, hρD k, hz0]
      have hdisc : ((D + z) * c) ^ 2 ≤ A * B' := by
        have hid : A * B' - ((D + z) * c) ^ 2 = Δ * ((D + z - r1) * (D + z - r2) - c ^ 2) := by
          dsimp only [A, B', Δ]; ring
        have h1 : 0 ≤ (D + z - r1) * (D + z - r2) - c ^ 2 := by
          have hr1 : z ≤ D + z - r1 := by linarith [hρD j]
          have hr2 : z ≤ D + z - r2 := by linarith [hρD k]
          have hc1 : 0 ≤ c := hn j k
          have hc2 : c ≤ z := hz j k
          nlinarith
        nlinarith [hden_pos]
      have hcomp : A * ((D + z) * (r1 * v j ^ 2 - 2 * c * v j * v k + r2 * v k ^ 2) -
            Δ * (v j ^ 2 + v k ^ 2)) =
          (A * v j - (D + z) * c * v k) ^ 2 + (A * B' - ((D + z) * c) ^ 2) * v k ^ 2 := by
        dsimp only [A, B', Δ]; ring
      have hnn : 0 ≤ A * ((D + z) * (r1 * v j ^ 2 - 2 * c * v j * v k + r2 * v k ^ 2) -
          Δ * (v j ^ 2 + v k ^ 2)) := by
        rw [hcomp]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      have hge := nonneg_of_mul_nonneg_right hnn hA_pos
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2x2
      (div_nonneg (sq_nonneg (C j k)) (mul_nonneg hDz_pos.le hden_pos.le))
    have hlhs : C j k ^ 2 / ((D + z) * (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
        ((rho C ℓ j * rho C ℓ k - C j k ^ 2) * (v j ^ 2 + v k ^ 2)) =
        (1 / (D + z)) * C j k ^ 2 * (v j ^ 2 + v k ^ 2) := by
      field_simp [hDz_pos.ne', hden_pos.ne']
    have hrhs : C j k ^ 2 / ((D + z) * (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
        ((D + z) * (rho C ℓ j * v j ^ 2 - 2 * C j k * v j * v k + rho C ℓ k * v k ^ 2)) =
        (C j k ^ 2 / (rho C ℓ j * rho C ℓ k - C j k ^ 2)) *
          (rho C ℓ j * v j ^ 2 - 2 * C j k * v j * v k + rho C ℓ k * v k ^ 2) := by
      field_simp [hDz_pos.ne', hden_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  -- Sum hblock_ge over j, k
  have hsum_blocks : (1 / (D + z)) * ∑ j : I, bVal C j * v j ^ 2 ≤
      v ⬝ᵥ (walkM C ℓ *ᵥ v) - v ⬝ᵥ ((Matrix.diagonal (rho C ℓ) - C) *ᵥ v) := by
    rw [hdiff_quad]
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        Finset.sum_le_sum (s := Finset.univ) fun k _ => hblock_ge j k)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans ?_ h1
    have heval : (1 / 2) * ∑ j : I, ∑ k : I, (1 / (D + z)) * C j k ^ 2 * (v j ^ 2 + v k ^ 2) =
        (1 / (D + z)) * ∑ j : I, bVal C j * v j ^ 2 := by
      have hsplit : ∀ j k : I, (1 / (D + z)) * C j k ^ 2 * (v j ^ 2 + v k ^ 2) =
          (1 / (D + z)) * (C j k ^ 2 * v j ^ 2) + (1 / (D + z)) * (C j k ^ 2 * v k ^ 2) :=
        fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsym_sum : ∑ j : I, ∑ k : I, (1 / (D + z)) * (C j k ^ 2 * v k ^ 2) =
          ∑ j : I, ∑ k : I, (1 / (D + z)) * (C j k ^ 2 * v j ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hs.apply j k]
      rw [hsym_sum]
      have hfactor : ∑ j : I, ∑ k : I, (1 / (D + z)) * (C j k ^ 2 * v j ^ 2) =
          (1 / (D + z)) * ∑ j : I, bVal C j * v j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
      rw [hfactor]; ring
    exact heval.ge
  -- Bound diagonal difference rho j - 1 ≥ bVal C j / (Π * (1 + D))
  have hdiag_diff : (1 / (Pi_ * (1 + D))) * ∑ j : I, bVal C j * v j ^ 2 ≤
      v ⬝ᵥ ((Matrix.diagonal (rho C ℓ) - C) *ᵥ v) - v ⬝ᵥ ((1 - C) *ᵥ v) := by
    rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub]
    have h1 : v ⬝ᵥ (Matrix.diagonal (rho C ℓ) *ᵥ v) - v ⬝ᵥ ((1 : Matrix I I ℝ) *ᵥ v) =
        ∑ j : I, (rho C ℓ j - 1) * v j ^ 2 := by
      rw [one_mulVec]
      simp only [dotProduct, mulVec, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have h2 : (1 / (Pi_ * (1 + D))) * ∑ j : I, bVal C j * v j ^ 2 ≤
        ∑ j : I, (rho C ℓ j - 1) * v j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hrho_sq : rho C ℓ j ^ 2 = 1 + bVal C j / Pi_ := by
        dsimp only [Pi_, rho]
        exact sq_sqrt (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hPi_pos.le))
      have hrho_ge : (1 / (Pi_ * (1 + D))) * bVal C j ≤ rho C ℓ j - 1 := by
        have hsq_id : (rho C ℓ j - 1) * (rho C ℓ j + 1) = bVal C j / Pi_ := by linarith
        have hdiv : (1 / (Pi_ * (1 + D))) * bVal C j = (bVal C j / Pi_) / (1 + D) := by
          field_simp [hPi_pos.ne', (show 1 + D ≠ 0 by linarith)]
        rw [hdiv]
        have hle : (bVal C j / Pi_) / (1 + D) ≤ (bVal C j / Pi_) / (rho C ℓ j + 1) :=
          div_le_div_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hPi_pos.le)
            (by linarith [hρ1 j]) (by linarith [hρD j])
        have hcancel : (bVal C j / Pi_) / (rho C ℓ j + 1) = rho C ℓ j - 1 := by
          rw [← hsq_id, mul_div_cancel_right₀ _ (by linarith [hρ1 j])]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hrho_ge (sq_nonneg (v j))
      linarith
    linarith
  -- Combine both inequalities!
  have hdiag_g : v ⬝ᵥ ((1 - C + Matrix.diagonal (fun j => g * bVal C j)) *ᵥ v) =
      v ⬝ᵥ ((1 - C) *ᵥ v) + g * ∑ j : I, bVal C j * v j ^ 2 := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec, dotProduct, Finset.sum_eq_single j]
    · simp; ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  rw [hdiag_g]
  dsimp only [g]
  linarith [hsum_blocks, hdiag_diff,
    show (1 / (Pi_ * (1 + D)) + 1 / (D + z)) * ∑ j : I, bVal C j * v j ^ 2 =
      (1 / (Pi_ * (1 + D))) * ∑ j : I, bVal C j * v j ^ 2 +
      (1 / (D + z)) * ∑ j : I, bVal C j * v j ^ 2 by ring]

/-- Main theorem (aA.9): for any symmetric PSD lower bound `A ⪯ I - C + g diag(b)` and `A *ᵥ y = w`,
`w^T K(C) w ≤ w^T y - σ ∑ w_j^2 b_j`. -/
theorem walks_quad_bound {C : Matrix I I ℝ} (hs : C.IsSymm) (hn : ∀ i j, 0 ≤ C i j)
    (hd : ∀ i, C i i = 0) {ℓ z : ℝ} (hℓ0 : 0 ≤ ℓ) (hC : ‖C‖ ≤ ℓ) (hℓ1 : ℓ < 1)
    (hz : ∀ j k, C j k ≤ z) (hz0 : 0 ≤ z)
    {w : I → ℝ} (hw : ∀ j, 0 ≤ w j)
    {A : Matrix I I ℝ} (hAsym : A.IsSymm) (hApsd : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v))
    (hAle : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤
      let Pi_ := 1 + ℓ ^ 2
      let D := 1 + ℓ ^ 2 / (2 * Pi_)
      let g := 1 / (Pi_ * (1 + D)) + 1 / (D + z)
      v ⬝ᵥ ((1 - C + Matrix.diagonal (fun j => g * bVal C j)) *ᵥ v))
    {y : I → ℝ} (hy : A *ᵥ y = w) :
    let Pi_ := 1 + ℓ ^ 2
    let D := 1 + ℓ ^ 2 / (2 * Pi_)
    let σ := 1 / (Pi_ * (1 + D) * D ^ 2)
    (∑ j : I, ∑ k : I, w j * Minors.cofactor (1 + C) j k * w k) / (1 + C).permanent ≤
      w ⬝ᵥ y - σ * ∑ j : I, w j ^ 2 * bVal C j := by
  intro Pi_ D σ
  have hperm_pos : 0 < (1 + C).permanent := by
    rw [← permSub_univ]; exact permSub_pos hn hd _
  -- Step 1: w^T K(C) w ≤ w^T W w - σ ∑ w_j^2 b_j
  have hKW : (∑ j : I, ∑ k : I, w j * Minors.cofactor (1 + C) j k * w k) / (1 + C).permanent ≤
      w ⬝ᵥ (walkW C ℓ *ᵥ w) - σ * ∑ j : I, w j ^ 2 * bVal C j := by
    rw [div_le_iff₀ hperm_pos, sub_mul]
    have hsum_le : ∑ j : I, ∑ k : I, w j * Minors.cofactor (1 + C) j k * w k ≤
        ∑ j : I, ∑ k : I,
          w j * ((walkW C ℓ j k - (if j = k then σ * bVal C j else 0)) * (1 + C).permanent) * w k := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hw j)) (hw k)
      by_cases hjk : j = k
      · subst hjk; simp only [ite_true]; exact cofactor_diag_slack hs hn hd hℓ0 hC hℓ1 j
      · simp only [ite_eq_right hjk, sub_zero]; exact cofactor_off_le_walkW hs hn hd hℓ0 hC hℓ1 hjk
    refine hsum_le.trans_eq ?_
    have hexp : ∑ j : I, ∑ k : I,
          w j * ((walkW C ℓ j k - (if j = k then σ * bVal C j else 0)) * (1 + C).permanent) * w k =
        (∑ j : I, ∑ k : I, w j * (walkW C ℓ j k * w k) -
          ∑ j : I, ∑ k : I, if j = k then w j ^ 2 * (σ * bVal C j) else 0) * (1 + C).permanent := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with h
      · subst h; ring
      · ring
    rw [hexp]
    have h1 : ∑ j : I, ∑ k : I, w j * (walkW C ℓ j k * w k) = w ⬝ᵥ (walkW C ℓ *ᵥ w) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    have h2 : ∑ j : I, ∑ k : I, (if j = k then w j ^ 2 * (σ * bVal C j) else 0) =
        σ * ∑ j : I, w j ^ 2 * bVal C j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [h1, h2, sub_mul]
  -- Step 2: 4-line inverse reversal: w^T W w ≤ w^T y
  have hWy : w ⬝ᵥ (walkW C ℓ *ᵥ w) ≤ w ⬝ᵥ y := by
    let x := walkW C ℓ *ᵥ w
    have hMx : walkM C ℓ *ᵥ x = w := by
      dsimp only [x]; rw [mulVec_mulVec, walkM_mul_walkW hs hn hd hC hℓ1, one_mulVec]
    have hxAx_le : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ w := by
      have h1 := (hAle x).trans (walkM_quad_ge hs hn hd hC hℓ1 hz hz0 x)
      rwa [hMx] at h1
    have hAy : x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ w := by rw [hy]
    have hyAx : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ w := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hAsym.eq, hy]
    have hyAy : y ⬝ᵥ (A *ᵥ y) = w ⬝ᵥ y := by rw [hy, dotProduct_comm]
    have hdiff_nn : 0 ≤ (x - y) ⬝ᵥ (A *ᵥ (x - y)) := hApsd (x - y)
    have hexp : (x - y) ⬝ᵥ (A *ᵥ (x - y)) = x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (A *ᵥ y) - y ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
    have hwx : w ⬝ᵥ x = x ⬝ᵥ w := dotProduct_comm w x
    linarith
  linarith

end SimplePathWalks

end Low
end Lieb
