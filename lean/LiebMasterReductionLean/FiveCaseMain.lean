module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.GroupTheory.PGroup
public import LiebMasterReductionLean.FiveCaseBasic
public import LiebMasterReductionLean.FiveCaseSchurAndLieb
public import LiebMasterReductionLean.FiveCaseBlockBounds
public import LiebMasterReductionLean.FiveCaseOrder3
public import LiebMasterReductionLean.FiveCaseOrder4
public import LiebMasterReductionLean.FiveCaseOrder5Crossing
public import LiebMasterReductionLean.FiveCaseOrder5Sym
public import LiebMasterReductionLean.FiveCaseOrder5F20
public import LiebMasterReductionLean.GiantLines

/-!
# Transitive actions on five letters

Only the transitive part of the order-five classification is needed.
Outside the affine group the word certificate yields at least 41 elements,
so the subgroup has index at most two.
-/
@[expose] public section


open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace LiebSubgroup

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def Y20_witnesses : List ((Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) × List ℕ) := [
  ((0,1,2,4,3), [52, 73, 35, 61, 83, 69, 34, 92, 26, 89, 47, 43, 5, 94, 27, 48, 10, 53, 40, 57, 74, 66, 88, 97, 31, 39, 77, 36, 44, 28, 15, 99, 32, 62, 45, 58, 93, 54, 71, 98, 59]),
  ((0,1,3,2,4), [93, 44, 63, 51, 87, 38, 84, 72, 30, 69, 26, 47, 5, 74, 31, 27, 10, 49, 98, 56, 68, 52, 35, 92, 89, 43, 57, 40, 97, 94, 48, 32, 15, 54, 36, 78, 29, 73, 61, 53, 66]),
  ((0,1,3,4,2), [56, 83, 40, 26, 53, 38, 96, 47, 34, 5, 27, 39, 10, 88, 61, 31, 45, 76, 58, 43, 81, 63, 48, 15, 32, 44, 66, 93, 36, 25, 41, 30, 28, 86, 68, 49, 20, 37, 71, 98, 51]),
  ((0,1,4,2,3), [89, 82, 33, 59, 44, 52, 26, 35, 47, 5, 40, 27, 10, 87, 94, 49, 38, 64, 57, 31, 62, 36, 15, 45, 32, 99, 92, 69, 29, 43, 74, 34, 48, 41, 67, 37, 20, 25, 79, 97, 84]),
  ((0,1,4,3,2), [40, 39, 53, 33, 96, 88, 26, 82, 74, 67, 47, 61, 5, 27, 66, 10, 58, 45, 44, 76, 38, 31, 93, 72, 87, 54, 52, 92, 59, 15, 32, 71, 49, 63, 25, 36, 98, 43, 81, 41, 78]),
  ((0,2,1,3,4), [73, 97, 48, 67, 42, 64, 88, 39, 51, 84, 30, 26, 5, 56, 89, 35, 31, 10, 77, 28, 53, 93, 44, 72, 69, 47, 98, 49, 52, 74, 27, 36, 15, 61, 40, 94, 58, 33, 82, 54, 32]),
  ((0,2,1,4,3), [35, 48, 34, 52, 42, 83, 26, 68, 5, 73, 10, 28, 40, 57, 39, 31, 47, 88, 36, 27, 93, 15, 53, 45, 33, 44, 62, 49, 67, 98, 41, 32, 20, 58, 25, 38, 30, 43, 29, 72, 37]),
  ((0,2,3,1,4), [63, 49, 98, 30, 91, 42, 51, 26, 38, 5, 31, 43, 10, 68, 35, 29, 78, 56, 96, 47, 61, 76, 27, 15, 36, 48, 73, 83, 40, 34, 88, 45, 39, 32, 66, 81, 28, 20, 41, 53, 58]),
  ((0,2,3,4,1), [91, 87, 26, 73, 61, 83, 57, 45, 42, 65, 38, 34, 5, 70, 43, 39, 10, 92, 31, 96, 88, 53, 66, 47, 62, 25, 27, 67, 30, 44, 15, 48, 50, 76, 36, 97, 71, 93, 58, 51, 98]),
  ((0,2,4,3,1), [26, 39, 56, 45, 62, 33, 42, 82, 5, 87, 10, 44, 31, 67, 61, 25, 47, 38, 27, 43, 15, 92, 36, 49, 30, 72, 66, 35, 52, 71, 32, 48, 20, 97, 41, 29, 46, 34, 51, 40, 57]),
  ((0,3,1,2,4), [69, 62, 37, 97, 48, 30, 84, 44, 26, 5, 49, 31, 10, 67, 74, 28, 42, 77, 89, 35, 94, 40, 15, 29, 36, 54, 72, 82, 33, 47, 87, 38, 27, 45, 99, 41, 20, 34, 59, 52, 64]),
  ((0,3,2,1,4), [49, 43, 98, 92, 37, 51, 68, 30, 86, 62, 26, 74, 5, 31, 54, 10, 97, 29, 78, 48, 91, 56, 42, 35, 73, 67, 72, 15, 36, 59, 83, 28, 77, 34, 40, 53, 96, 47, 61, 45, 58]),
  ((0,3,2,4,1), [43, 26, 92, 37, 45, 66, 34, 57, 5, 62, 10, 31, 48, 97, 42, 39, 25, 71, 44, 30, 51, 15, 67, 28, 36, 47, 77, 27, 82, 56, 49, 35, 72, 20, 33, 41, 38, 46, 87, 32, 40]),
  ((0,3,4,1,2), [94, 26, 64, 37, 86, 49, 71, 33, 40, 5, 38, 45, 10, 99, 42, 31, 69, 51, 91, 29, 56, 96, 34, 15, 43, 25, 79, 74, 47, 36, 54, 27, 41, 39, 61, 76, 30, 20, 48, 84, 89]),
  ((0,3,4,2,1), [26, 45, 60, 86, 44, 37, 56, 54, 75, 33, 67, 99, 5, 38, 72, 79, 10, 91, 31, 65, 25, 49, 42, 80, 61, 59, 85, 66, 64, 15, 52, 43, 84, 70, 30, 96, 36, 47, 29, 27, 34]),
  ((0,4,1,2,3), [58, 32, 75, 93, 89, 26, 52, 74, 48, 65, 44, 35, 5, 70, 49, 40, 10, 63, 37, 80, 98, 54, 28, 94, 57, 31, 59, 33, 99, 62, 36, 45, 15, 29, 50, 42, 68, 78, 85, 83, 90]),
  ((0,4,1,3,2), [32, 40, 59, 26, 94, 39, 48, 53, 5, 58, 10, 45, 37, 99, 64, 31, 28, 44, 33, 49, 15, 63, 42, 25, 36, 79, 69, 41, 84, 74, 38, 29, 68, 20, 47, 30, 27, 35, 54, 46, 89]),
  ((0,4,2,1,3), [49, 32, 43, 26, 69, 35, 58, 89, 5, 63, 94, 10, 37, 29, 48, 40, 31, 74, 45, 36, 54, 15, 68, 99, 34, 42, 28, 33, 59, 25, 41, 79, 20, 73, 39, 47, 44, 27, 38, 46, 64]),
  ((0,4,2,3,1), [32, 26, 92, 45, 62, 43, 54, 88, 81, 73, 39, 66, 5, 44, 71, 10, 37, 97, 31, 59, 25, 48, 67, 53, 93, 86, 58, 98, 91, 15, 51, 49, 77, 36, 42, 28, 72, 64, 30, 33, 52]),
  ((0,4,3,1,2), [38, 32, 60, 59, 26, 71, 94, 49, 53, 75, 40, 98, 5, 45, 78, 10, 64, 43, 65, 37, 58, 51, 31, 29, 99, 80, 85, 15, 83, 25, 70, 42, 69, 48, 34, 79, 63, 36, 56, 39, 84])
]

private def evalCodePerm (y : Equiv.Perm (Fin 5)) (code : ℕ) : Equiv.Perm (Fin 5) :=
  let c5 := mkP5 1 2 3 4 0
  let t := code / 25
  let a := (code % 25) / 5
  let b := code % 5
  if t = 0 then c5 ^ a
  else if t = 1 then c5 ^ a * y * c5 ^ b
  else if t = 2 then c5 ^ a * y * c5 ^ b * y
  else c5 ^ a * y * c5 ^ b * y * c5

private def permKey (σ : Equiv.Perm (Fin 5)) : ℕ :=
  (σ 0).val + 5 * ((σ 1).val + 5 * ((σ 2).val + 5 * ((σ 3).val + 5 * (σ 4).val)))

private def c5PowVal (a x : ℕ) : ℕ := (x + a) % 5

private def tupleApp (v : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (x : ℕ) : ℕ :=
  match x with
  | 0 => v.1.val | 1 => v.2.1.val | 2 => v.2.2.1.val | 3 => v.2.2.2.1.val | _ => v.2.2.2.2.val

private def evalCodeVal (v : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (code x : ℕ) : ℕ :=
  let t := code / 25
  let a := (code % 25) / 5
  let b := code % 5
  if t = 0 then c5PowVal a x
  else if t = 1 then c5PowVal a (tupleApp v (c5PowVal b x))
  else if t = 2 then c5PowVal a (tupleApp v (c5PowVal b (tupleApp v x)))
  else c5PowVal a (tupleApp v (c5PowVal b (tupleApp v (c5PowVal 1 x))))

private def evalCodeKey (v : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) (code : ℕ) : ℕ :=
  evalCodeVal v code 0 + 5 * (evalCodeVal v code 1 + 5 * (evalCodeVal v code 2 +
    5 * (evalCodeVal v code 3 + 5 * evalCodeVal v code 4)))

private def isStrictAsc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictAsc (b :: rest)

private lemma isStrictAsc_gt : ∀ (a : ℕ) (L : List ℕ), isStrictAsc (a :: L) = true → ∀ x ∈ L, a < x := by
  intro a L
  induction L generalizing a with
  | nil => intro _ x hx; cases hx
  | cons b rest ih =>
    intro h x hx
    simp only [isStrictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 x hx')

private lemma isStrictAsc_nodup : ∀ (L : List ℕ), isStrictAsc L = true → L.Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro h
    refine List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (isStrictAsc_gt a rest h a ha), ?_⟩
    cases rest with
    | nil => exact List.nodup_nil
    | cons b bs =>
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact ih h.2

private lemma evalCodePerm_mem {K : Subgroup (Equiv.Perm (Fin 5))}
    (hc5 : mkP5 1 2 3 4 0 ∈ K) {y : Equiv.Perm (Fin 5)} (hy : y ∈ K) (code : ℕ) :
    evalCodePerm y code ∈ K := by
  unfold evalCodePerm; dsimp only
  split_ifs
  · exact Subgroup.pow_mem _ hc5 _
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hc5 _) hy) (Subgroup.pow_mem _ hc5 _)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hc5 _) hy)
      (Subgroup.pow_mem _ hc5 _)) hy
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ hc5 _) hy) (Subgroup.pow_mem _ hc5 _)) hy) hc5

private lemma evalCodeKey_eq (y : Equiv.Perm (Fin 5)) (code : ℕ) :
    permKey (evalCodePerm y code) = evalCodeKey (y 0, y 1, y 2, y 3, y 4) code := by
  have hc5_val : ∀ (a : Fin 5) (x : Fin 5), ((mkP5 1 2 3 4 0 ^ a.val) x).val = (x.val + a.val) % 5 := by decide
  have hc5_pow : ∀ (a : ℕ) (ha : a < 5) (x : Fin 5), ((mkP5 1 2 3 4 0 ^ a) x).val = c5PowVal a x.val :=
    fun a ha x => hc5_val ⟨a, ha⟩ x
  have hy_app : ∀ x : Fin 5, (y x).val = tupleApp (y 0, y 1, y 2, y 3, y 4) x.val := fun x => by
    fin_cases x <;> rfl
  have hval : ∀ x : Fin 5, (evalCodePerm y code x).val = evalCodeVal (y 0, y 1, y 2, y 3, y 4) code x.val := by
    intro x
    have ha : (code % 25) / 5 < 5 := by omega
    have hb : code % 5 < 5 := by omega
    unfold evalCodePerm evalCodeVal; dsimp only
    split_ifs
    · exact hc5_pow _ ha x
    · simp only [Equiv.Perm.mul_apply]
      rw [hc5_pow _ ha, hy_app, hc5_pow _ hb]
    · simp only [Equiv.Perm.mul_apply]
      rw [hc5_pow _ ha, hy_app, hc5_pow _ hb, hy_app]
    · simp only [Equiv.Perm.mul_apply]
      rw [hc5_pow _ ha, hy_app, hc5_pow _ hb, hy_app]
      have h1 : (mkP5 1 2 3 4 0 x).val = c5PowVal 1 x.val := by simpa using hc5_pow 1 (by omega) x
      rw [h1]
  unfold permKey evalCodeKey
  rw [hval 0, hval 1, hval 2, hval 3, hval 4]; rfl

private lemma Y20_witnesses_ok :
    Y20_witnesses.all (fun p => decide (p.2.length = 41) && isStrictAsc (p.2.map (evalCodeKey p.1))) = true := by
  decide

private lemma card_ge_41_of_not_F20 {K : Subgroup (Equiv.Perm (Fin 5))}
    (hc5K : mkP5 1 2 3 4 0 ∈ K) {y : Equiv.Perm (Fin 5)} (hyK : y ∈ K)
    (hy0 : y 0 = 0) (hyF : y ∉ F20Subgroup) : 41 ≤ Fintype.card K := by
  have hy_in : ∃ ws, ((y 0, y 1, y 2, y 3, y 4), ws) ∈ Y20_witnesses := by
    have hneq0 : ∀ i : Fin 4, y i.succ ≠ 0 := fun i h =>
      absurd (y.injective (h.trans hy0.symm)) (Fin.succ_ne_zero i)
    let p1 : Fin 4 := (y 1).pred (hneq0 0)
    let p2 : Fin 4 := (y 2).pred (hneq0 1)
    let p3 : Fin 4 := (y 3).pred (hneq0 2)
    let p4 : Fin 4 := (y 4).pred (hneq0 3)
    have hp1 : p1.succ = y 1 := Fin.succ_pred _ _
    have hp2 : p2.succ = y 2 := Fin.succ_pred _ _
    have hp3 : p3.succ = y 3 := Fin.succ_pred _ _
    have hp4 : p4.succ = y 4 := Fin.succ_pred _ _
    have hdisj : p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro h; have hs := congrArg Fin.succ h
      · rw [hp1, hp2] at hs; exact absurd (y.injective hs) (by decide)
      · rw [hp1, hp3] at hs; exact absurd (y.injective hs) (by decide)
      · rw [hp1, hp4] at hs; exact absurd (y.injective hs) (by decide)
      · rw [hp2, hp3] at hs; exact absurd (y.injective hs) (by decide)
      · rw [hp2, hp4] at hs; exact absurd (y.injective hs) (by decide)
      · rw [hp3, hp4] at hs; exact absurd (y.injective hs) (by decide)
    have hF20_fix0_b :
        (List.finRange 4).all (fun a => (List.finRange 4).all (fun b =>
        (List.finRange 4).all (fun c => (List.finRange 4).all (fun d =>
          decide (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ||
          Y20_witnesses.any (fun p => decide (p.1 = (0, a.succ, b.succ, c.succ, d.succ))) ||
          decide ((a.succ, b.succ, c.succ, d.succ) = (1, 2, 3, 4)) ||
          decide ((a.succ, b.succ, c.succ, d.succ) = (4, 3, 2, 1)) ||
          decide ((a.succ, b.succ, c.succ, d.succ) = (2, 4, 1, 3)) ||
          decide ((a.succ, b.succ, c.succ, d.succ) = (3, 1, 4, 2)))))) = true := by decide
    have hraw := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hF20_fix0_b
      p1 (List.mem_finRange _)) p2 (List.mem_finRange _)) p3 (List.mem_finRange _)) p4 (List.mem_finRange _)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hraw
    have hcase : Y20_witnesses.any (fun p => decide (p.1 = (0, y 1, y 2, y 3, y 4))) = true ∨
        (y 1, y 2, y 3, y 4) = (1, 2, 3, 4) ∨
        (y 1, y 2, y 3, y 4) = (4, 3, 2, 1) ∨
        (y 1, y 2, y 3, y 4) = (2, 4, 1, 3) ∨
        (y 1, y 2, y 3, y 4) = (3, 1, 4, 2) := by
      rcases hraw with ((((heq | hY) | h1) | h2) | h3) | h4
      · exfalso; rcases heq with h | h | h | h | h | h
        · exact hdisj.1 h
        · exact hdisj.2.1 h
        · exact hdisj.2.2.1 h
        · exact hdisj.2.2.2.1 h
        · exact hdisj.2.2.2.2.1 h
        · exact hdisj.2.2.2.2.2 h
      · rw [hp1, hp2, hp3, hp4] at hY; exact Or.inl hY
      · rw [hp1, hp2, hp3, hp4] at h1; exact Or.inr (Or.inl h1)
      · rw [hp1, hp2, hp3, hp4] at h2; exact Or.inr (Or.inr (Or.inl h2))
      · rw [hp1, hp2, hp3, hp4] at h3; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · rw [hp1, hp2, hp3, hp4] at h4; exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    have hf4_mem : mkP5 0 2 4 1 3 ∈ F20Subgroup := Subgroup.subset_closure (by simp)
    rcases hcase with hY | h1 | h2 | h3 | h4
    · obtain ⟨⟨v, ws⟩, hmem, hv⟩ := List.any_eq_true.mp hY
      have hv' : v = (y 0, y 1, y 2, y 3, y 4) := by rw [hy0]; exact of_decide_eq_true hv
      exact ⟨ws, hv' ▸ hmem⟩
    · exfalso; apply hyF
      have heq : y = 1 := by
        apply Equiv.ext; intro i; fin_cases i
        · exact hy0
        · exact congrArg Prod.fst h1
        · exact congrArg (fun t => t.2.1) h1
        · exact congrArg (fun t => t.2.2.1) h1
        · exact congrArg (fun t => t.2.2.2) h1
      rw [heq]; exact Subgroup.one_mem _
    · exfalso; apply hyF
      have heq : y = mkP5 0 2 4 1 3 ^ 2 := by
        have hv : (mkP5 0 2 4 1 3 ^ 2) 0 = 0 ∧ (mkP5 0 2 4 1 3 ^ 2) 1 = 4 ∧ (mkP5 0 2 4 1 3 ^ 2) 2 = 3 ∧
            (mkP5 0 2 4 1 3 ^ 2) 3 = 2 ∧ (mkP5 0 2 4 1 3 ^ 2) 4 = 1 := by decide
        apply Equiv.ext; intro i; fin_cases i
        · change y 0 = (mkP5 0 2 4 1 3 ^ 2) 0; rw [hy0, hv.1]
        · change y 1 = (mkP5 0 2 4 1 3 ^ 2) 1; rw [hv.2.1]; exact congrArg Prod.fst h2
        · change y 2 = (mkP5 0 2 4 1 3 ^ 2) 2; rw [hv.2.2.1]; exact congrArg (fun t => t.2.1) h2
        · change y 3 = (mkP5 0 2 4 1 3 ^ 2) 3; rw [hv.2.2.2.1]; exact congrArg (fun t => t.2.2.1) h2
        · change y 4 = (mkP5 0 2 4 1 3 ^ 2) 4; rw [hv.2.2.2.2]; exact congrArg (fun t => t.2.2.2) h2
      rw [heq]; exact Subgroup.pow_mem _ hf4_mem 2
    · exfalso; apply hyF
      have heq : y = mkP5 0 2 4 1 3 := by
        have hv : mkP5 0 2 4 1 3 0 = 0 ∧ mkP5 0 2 4 1 3 1 = 2 ∧ mkP5 0 2 4 1 3 2 = 4 ∧
            mkP5 0 2 4 1 3 3 = 1 ∧ mkP5 0 2 4 1 3 4 = 3 := by decide
        apply Equiv.ext; intro i; fin_cases i
        · change y 0 = mkP5 0 2 4 1 3 0; rw [hy0, hv.1]
        · change y 1 = mkP5 0 2 4 1 3 1; rw [hv.2.1]; exact congrArg Prod.fst h3
        · change y 2 = mkP5 0 2 4 1 3 2; rw [hv.2.2.1]; exact congrArg (fun t => t.2.1) h3
        · change y 3 = mkP5 0 2 4 1 3 3; rw [hv.2.2.2.1]; exact congrArg (fun t => t.2.2.1) h3
        · change y 4 = mkP5 0 2 4 1 3 4; rw [hv.2.2.2.2]; exact congrArg (fun t => t.2.2.2) h3
      rw [heq]; exact hf4_mem
    · exfalso; apply hyF
      have heq : y = mkP5 0 2 4 1 3 ^ 3 := by
        have hv : (mkP5 0 2 4 1 3 ^ 3) 0 = 0 ∧ (mkP5 0 2 4 1 3 ^ 3) 1 = 3 ∧ (mkP5 0 2 4 1 3 ^ 3) 2 = 1 ∧
            (mkP5 0 2 4 1 3 ^ 3) 3 = 4 ∧ (mkP5 0 2 4 1 3 ^ 3) 4 = 2 := by decide
        apply Equiv.ext; intro i; fin_cases i
        · change y 0 = (mkP5 0 2 4 1 3 ^ 3) 0; rw [hy0, hv.1]
        · change y 1 = (mkP5 0 2 4 1 3 ^ 3) 1; rw [hv.2.1]; exact congrArg Prod.fst h4
        · change y 2 = (mkP5 0 2 4 1 3 ^ 3) 2; rw [hv.2.2.1]; exact congrArg (fun t => t.2.1) h4
        · change y 3 = (mkP5 0 2 4 1 3 ^ 3) 3; rw [hv.2.2.2.1]; exact congrArg (fun t => t.2.2.1) h4
        · change y 4 = (mkP5 0 2 4 1 3 ^ 3) 4; rw [hv.2.2.2.2]; exact congrArg (fun t => t.2.2.2) h4
      rw [heq]; exact Subgroup.pow_mem _ hf4_mem 3
  obtain ⟨ws, hws_mem⟩ := hy_in
  have hok := List.all_eq_true.mp Y20_witnesses_ok _ hws_mem
  simp only [Bool.and_eq_true] at hok
  have hlen : ws.length = 41 := of_decide_eq_true hok.1
  have hnodup_keys : (ws.map (evalCodeKey (y 0, y 1, y 2, y 3, y 4))).Nodup := isStrictAsc_nodup _ hok.2
  have hmap_eq : (ws.map (evalCodePerm y)).map permKey = ws.map (evalCodeKey (y 0, y 1, y 2, y 3, y 4)) := by
    rw [List.map_map]; apply List.map_congr_left; intro c _; exact evalCodeKey_eq y c
  have hnodup_perms : (ws.map (evalCodePerm y)).Nodup := by
    rw [← hmap_eq] at hnodup_keys; exact List.Nodup.of_map permKey hnodup_keys
  have hsub : (ws.map (evalCodePerm y)).toFinset ⊆ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ K) := by
    intro w hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, evalCodePerm_mem hc5K hyK c⟩
  have hfilt_card : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ K)).card = Fintype.card K := by
    rw [← Fintype.card_subtype]
  calc 41 = (ws.map (evalCodePerm y)).length := by rw [List.length_map, hlen]
    _ = (ws.map (evalCodePerm y)).toFinset.card := (List.toFinset_card_of_nodup hnodup_perms).symm
    _ ≤ (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ ∈ K)).card := Finset.card_le_card hsub
    _ = Fintype.card K := hfilt_card

private lemma c5_val_eq : ∀ k : Fin 5, mkP5 1 2 3 4 0 k = ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
  decide


theorem transitive_five (H : Subgroup (Equiv.Perm (Fin 5)))
    (htrans : ∀ x y : Fin 5, ∃ σ ∈ H, σ x = y) :
    ∃ g : Equiv.Perm (Fin 5), H.map (MulAut.conj g).toMonoidHom ≤ F20Subgroup ∨
      alternatingGroup (Fin 5) ≤ H := by
  -- Step 3.1: `5 ∣ Nat.card H` via explicit bijection `H ≃ Fin 5 × Stab_H(0)`!
  let pick : Fin 5 → Equiv.Perm (Fin 5) := fun y => Classical.choose (htrans 0 y)
  have hpick_mem : ∀ y : Fin 5, pick y ∈ H := fun y => (Classical.choose_spec (htrans 0 y)).1
  have hpick_app : ∀ y : Fin 5, pick y 0 = y := fun y => (Classical.choose_spec (htrans 0 y)).2
  let Stab0 : Type := { σ : H // σ.1 0 = 0 }
  let eOS : H ≃ Fin 5 × Stab0 :=
    { toFun := fun σ =>
        (σ.1 0, ⟨⟨(pick (σ.1 0))⁻¹ * σ.1, Subgroup.mul_mem _ (Subgroup.inv_mem _ (hpick_mem _)) σ.2⟩, by
          rw [Equiv.Perm.mul_apply]; change (pick (σ.1 0)).symm (σ.1 0) = 0
          conv_lhs => arg 2; rw [← hpick_app (σ.1 0)]
          exact Equiv.symm_apply_apply _ _⟩)
      invFun := fun p => ⟨pick p.1 * p.2.1.1, Subgroup.mul_mem _ (hpick_mem p.1) p.2.1.2⟩
      left_inv := fun σ => Subtype.ext (by simp)
      right_inv := fun p => by
        rcases p with ⟨y, ⟨s, hs⟩⟩
        have hy : (pick y * s.1) 0 = y := by simp [Equiv.Perm.mul_apply, hs, hpick_app]
        ext
        · exact congrArg Fin.val hy
        · simp [hy] }
  have h5dvd : 5 ∣ Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eOS, Fintype.card_prod, Fintype.card_fin]
    exact dvd_mul_right 5 _
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card' 5 h5dvd
  have hc5_pow : c.1 ^ 5 = 1 := by
    have h := pow_orderOf_eq_one c
    rw [hc_ord] at h
    exact congrArg Subtype.val h
  have hc5_ne1 : c.1 ≠ 1 := by
    intro h1
    have hce : c = 1 := Subtype.ext h1
    rw [hce, orderOf_one] at hc_ord
    omega
  have hconj5 : ∀ x : Equiv.Perm (Fin 5), x ^ 5 = 1 → x ≠ 1 →
      ∃ g : Equiv.Perm (Fin 5), g * x * g⁻¹ = mkP5 1 2 3 4 0 := by
    intro x hx5 hx1
    have hex_move : ∃ a : Fin 5, x a ≠ a := by
      by_contra hall; push Not at hall; exact hx1 (Equiv.ext hall)
    obtain ⟨a0, ha0⟩ := hex_move
    have hstep_ne : ∀ k : ℕ, 1 ≤ k → k < 5 → (x ^ k) a0 ≠ a0 := by
      intro k hk1 hk5 hfix_k
      have hmul : ∀ m : ℕ, (x ^ (m * k)) a0 = a0 := by
        intro m; induction m with
        | zero => simp
        | succ r ih =>
          rw [show (r + 1) * k = r * k + k by ring, pow_add, Equiv.Perm.mul_apply, hfix_k, ih]
      have hex_m : ∃ m : ℕ, (m * k) % 5 = 1 := by
        have h4 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases h4 with rfl | rfl | rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨4, rfl⟩
      obtain ⟨m, hm⟩ := hex_m
      have h1 : x ^ (m * k) = x := by
        conv_lhs => rw [← Nat.div_add_mod (m * k) 5, pow_add, pow_mul, hx5, one_pow, one_mul, hm, pow_one]
      have := hmul m; rw [h1] at this; exact ha0 this
    have hinj : Function.Injective (fun k : Fin 5 => (x ^ k.val) a0) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      wlog hlt : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      have hdiff : (x ^ (j.val - i.val)) a0 = a0 := by
        have h1 : (x ^ i.val) ((x ^ (j.val - i.val)) a0) = (x ^ i.val) a0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), hij]
        exact (x ^ i.val).injective h1
      exact hstep_ne (j.val - i.val) (by omega) (by omega) hdiff
    let h : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun k : Fin 5 => (x ^ k.val) a0)
      (Finite.injective_iff_bijective.mp hinj)
    refine ⟨h⁻¹, ?_⟩
    apply Equiv.ext; intro k
    rw [c5_val_eq k]
    apply h.injective
    simp only [Equiv.Perm.mul_apply, inv_inv]
    rw [show h (h⁻¹ (x (h k))) = x (h k) from Equiv.apply_symm_apply h _]
    change x ((x ^ k.val) a0) = (x ^ ((k.val + 1) % 5)) a0
    have hpow : x * x ^ k.val = x ^ ((k.val + 1) % 5) := by
      rw [← pow_succ']
      conv_lhs => rw [← Nat.div_add_mod (k.val + 1) 5, pow_add, pow_mul, hx5, one_pow, one_mul]
    exact Equiv.congr_fun hpow a0
  obtain ⟨g, hg⟩ := hconj5 c.1 hc5_pow hc5_ne1
  refine ⟨g, ?_⟩
  let K := H.map (MulAut.conj g).toMonoidHom
  have hc5K : mkP5 1 2 3 4 0 ∈ K := ⟨c.1, c.2, by simpa [MulAut.conj_apply] using hg⟩
  by_cases hleF : K ≤ F20Subgroup
  · exact Or.inl hleF
  · right
    have hex : ∃ x ∈ K, x ∉ F20Subgroup := by
      by_contra h; push Not at h; exact hleF h
    obtain ⟨x, hxK, hxF⟩ := hex
    -- Shift `x` by `c5^r` so `y = c5^r * x` fixes `0`!
    let c5 := mkP5 1 2 3 4 0
    have hc5_add : ∀ (r a : Fin 5), (c5 ^ r.val) a = a + r := by decide
    let r : Fin 5 := -(x 0)
    have hr : (c5 ^ r.val * x) 0 = 0 := by
      rw [Equiv.Perm.mul_apply, hc5_add r (x 0)]; simp [r]
    let y := c5 ^ r.val * x
    have hyK : y ∈ K := Subgroup.mul_mem _ (Subgroup.pow_mem _ hc5K r.val) hxK
    have hyF : y ∉ F20Subgroup := by
      intro hy_in
      have hc5F : c5 ∈ F20Subgroup := Subgroup.subset_closure (by simp [c5])
      have hx_in : x ∈ F20Subgroup := by
        have : x = (c5 ^ r.val)⁻¹ * y := by simp [y]
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hc5F r.val)) hy_in
      exact hxF hx_in
    have hcard_ge : 41 ≤ Fintype.card K := card_ge_41_of_not_F20 hc5K hyK hr hyF
    have hcard : 41 ≤ Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr ((MulAut.conj g).subgroupMap H).toEquiv]
      exact hcard_ge
    apply Equiv.Perm.alternatingGroup_le_of_index_le_two
    have hm := H.card_mul_index
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm _),Fintype.card_perm,Fintype.card_fin] at hm
    change Nat.card H * H.index = 120 at hm
    by_contra! ht
    have := Nat.mul_le_mul hcard (show 3 ≤ H.index from ht)
    omega

end LiebSubgroup
