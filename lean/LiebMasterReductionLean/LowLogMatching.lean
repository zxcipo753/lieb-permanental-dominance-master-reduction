module

public import LiebMasterReductionLean.LowMatching

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Low
open Real Set Filter

section DimerLog
variable {I : Type} [DecidableEq I]

theorem raw_erase_zero {w : Dimers.Weights I} {i : I}
    (h0 : ∀ j, w i j = 0 ∧ w j i = 0) (l : List (I × I)) (S : Finset I) :
    Dimers.raw w l S = Dimers.raw w l (S.erase i) := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih =>
    rw [Dimers.raw, Dimers.raw, ih S]
    congr 1
    by_cases h1 : e.1 = i
    · rw [h1, (h0 e.2).1]; simp
    by_cases h2 : e.2 = i
    · rw [h2, (h0 e.1).2]; simp
    have hlive : Dimers.live e S ↔ Dimers.live e (S.erase i) := by
      simp [Dimers.live, Finset.mem_erase, h1, h2]
    have hflag : Dimers.flag e S = Dimers.flag e (S.erase i) := by
      unfold Dimers.flag; simp [hlive]
    have hcut : (Dimers.cut e S).erase i = Dimers.cut e (S.erase i) := by
      ext x; simp only [Dimers.cut, Finset.mem_erase]; tauto
    rw [hflag, ih (Dimers.cut e S), hcut]

theorem raw_erase_le {w : Dimers.Weights I} (hn : ∀ a b, a ≠ b → 0 ≤ w a b)
    (i : I) (l : List (I × I)) (S : Finset I) :
    Dimers.raw w l (S.erase i) ≤ Dimers.raw w l S := by
  induction l generalizing S with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [Dimers.raw, Dimers.raw]
    refine add_le_add (ih S) ?_
    by_cases he : Dimers.live e (S.erase i)
    · have heS : Dimers.live e S :=
        ⟨Finset.mem_of_mem_erase he.1, Finset.mem_of_mem_erase he.2.1, he.2.2⟩
      simp only [Dimers.flag, ite_eq_left he, ite_eq_left heS, mul_one]
      have hcut : Dimers.cut e (S.erase i) = (Dimers.cut e S).erase i := by
        ext x; simp only [Dimers.cut, Finset.mem_erase]; tauto
      rw [hcut]
      exact mul_le_mul_of_nonneg_left (ih (Dimers.cut e S)) (hn _ _ he.2.2)
    · simp only [Dimers.flag, ite_eq_right he, mul_zero, zero_mul]
      by_cases heS : Dimers.live e S
      · simp only [ite_eq_left heS, mul_one]
        exact mul_nonneg (hn _ _ heS.2.2)
          (zero_le_one.trans (Dimers.raw_mono hn (fun _ _ _ => le_rfl) l _).1)
      · simp [heS]

variable [Fintype I]

theorem Z_erase_zero {w : Dimers.Weights I} {i : I}
    (h0 : ∀ j, w i j = 0 ∧ w j i = 0) (S : Finset I) :
    Dimers.Z w S = Dimers.Z w (S.erase i) :=
  raw_erase_zero h0 _ S

theorem Z_erase_le {w : Dimers.Weights I} (hn : ∀ a b, a ≠ b → 0 ≤ w a b)
    (i : I) (S : Finset I) :
    Dimers.Z w (S.erase i) ≤ Dimers.Z w S :=
  raw_erase_le hn i _ S

theorem Z_expand_at (w : Dimers.Weights I) {S : Finset I} {i : I} (hi : i ∈ S) :
    Dimers.Z w S = Dimers.Z w (S.erase i) +
      ∑ j ∈ S.erase i, (w i j + w j i) * Dimers.Z w ((S.erase i).erase j) := by
  let w0 : Dimers.Weights I := fun a b => if a = i ∨ b = i then 0 else w a b
  let d : Dimers.Weights I := fun a b => if a = i ∨ b = i then w a b else 0
  have hsum : w = w0 + d := by
    funext a b
    dsimp only [w0, d, Pi.add_apply]
    split_ifs <;> ring
  have hstar : Dimers.starAt i d := by
    intro a b ha hb; simp [d, ha, hb]
  have hw0_zero : ∀ j, w0 i j = 0 ∧ w0 j i = 0 := fun j => by simp [w0]
  have hw0_eq (T : Finset I) (hiT : i ∉ T) : Dimers.Z w0 T = Dimers.Z w T :=
    Dimers.raw_eq (fun a ha b hb _ => by
      have ha' : a ≠ i := fun h => hiT (h ▸ ha)
      have hb' : b ≠ i := fun h => hiT (h ▸ hb)
      simp [w0, ha', hb']) _
  nth_rw 1 [hsum]
  rw [Dimers.star_change hstar w0 S, Z_erase_zero hw0_zero S,
    hw0_eq (S.erase i) (Finset.notMem_erase i S)]
  congr 1
  unfold Dimers.sumEdge
  rw [← Finset.add_sum_erase _ _ hi]
  have hfirst : ∑ j ∈ S.erase i, d i j * Dimers.Z w0 ((S.erase i).erase j) =
      ∑ j ∈ S.erase i, w i j * Dimers.Z w ((S.erase i).erase j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [d, true_or, ite_true]
    rw [hw0_eq _ (fun h => Finset.notMem_erase i S (Finset.mem_of_mem_erase h))]
  have hsecond : ∑ a ∈ S.erase i, ∑ b ∈ S.erase a, d a b * Dimers.Z w0 ((S.erase a).erase b) =
      ∑ j ∈ S.erase i, w j i * Dimers.Z w ((S.erase i).erase j) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hai : a ≠ i := (Finset.mem_erase.mp ha).1
    have hi_mem : i ∈ S.erase a := Finset.mem_erase.mpr ⟨hai.symm, hi⟩
    rw [Finset.sum_eq_single i]
    · simp only [d, or_true, ite_true]
      rw [Finset.erase_right_comm,
        hw0_eq _ (fun h => Finset.notMem_erase i S (Finset.mem_of_mem_erase h))]
    · intro b _ hbi; simp [d, hai, hbi]
    · intro hm; exact absurd hi_mem hm
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem Z_expand_le {w : Dimers.Weights I} (hn : ∀ a b, a ≠ b → 0 ≤ w a b)
    {S : Finset I} {i : I} (hi : i ∈ S) :
    Dimers.Z w S ≤ (1 + ∑ j ∈ S.erase i, (w i j + w j i)) * Dimers.Z w (S.erase i) := by
  rw [Z_expand_at w hi, add_mul, one_mul, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact mul_le_mul_of_nonneg_left (Z_erase_le hn j (S.erase i))
    (add_nonneg (hn i j hne) (hn j i hne.symm))

theorem Z_expand_two_le {w : Dimers.Weights I} (hn : ∀ a b, a ≠ b → 0 ≤ w a b)
    {A : I → I → ℝ} (hA : ∀ a b, a ≠ b → w a b + w b a ≤ A a b)
    {S : Finset I} {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    let Sij := (S.erase i).erase j
    Dimers.Z w S ≤
      ((1 + ∑ r ∈ Sij, A i r) * (1 + ∑ l ∈ Sij, A j l) + A i j) * Dimers.Z w Sij := by
  intro Sij
  have hj_Si : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hZ_nn : 0 ≤ Dimers.Z w Sij := (Dimers.Z_pos hn Sij).le
  have hA_nn (a b : I) (hab : a ≠ b) : 0 ≤ A a b :=
    (add_nonneg (hn a b hab) (hn b a hab.symm)).trans (hA a b hab)
  have hsum_j_le : ∑ l ∈ Sij, (w j l + w l j) ≤ ∑ l ∈ Sij, A j l :=
    Finset.sum_le_sum fun l hl => hA j l (Finset.mem_erase.mp hl).1.symm
  have hSi_le : Dimers.Z w (S.erase i) ≤ (1 + ∑ l ∈ Sij, A j l) * Dimers.Z w Sij :=
    (Z_expand_le hn hj_Si).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum_j_le) hZ_nn)
  have hSir_le (r : I) (hr : r ∈ Sij) :
      Dimers.Z w ((S.erase i).erase r) ≤ (1 + ∑ l ∈ Sij, A j l) * Dimers.Z w Sij := by
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hj_Sir : j ∈ (S.erase i).erase r := Finset.mem_erase.mpr ⟨hrj.symm, hj_Si⟩
    have h1 := Z_expand_le hn hj_Sir
    have hsub : ((S.erase i).erase r).erase j = Sij.erase r := by
      dsimp only [Sij]; rw [Finset.erase_right_comm]
    rw [hsub] at h1
    have hsum_sub : ∑ l ∈ Sij.erase r, (w j l + w l j) ≤ ∑ l ∈ Sij, A j l := by
      refine (Finset.sum_le_sum fun l hl =>
        hA j l (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1.symm).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset r Sij)
        fun l hl _ => hA_nn j l (Finset.mem_erase.mp hl).1.symm
    have hZ_r : Dimers.Z w (Sij.erase r) ≤ Dimers.Z w Sij := Z_erase_le hn r Sij
    have hfac_nn : 0 ≤ 1 + ∑ l ∈ Sij, A j l :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun l hl => hA_nn j l (Finset.mem_erase.mp hl).1.symm)
    exact h1.trans (mul_le_mul (add_le_add le_rfl hsum_sub) hZ_r (Dimers.Z_pos hn _).le hfac_nn)
  rw [Z_expand_at w hi, ← Finset.add_sum_erase _ _ hj_Si]
  have hrest : ∑ r ∈ Sij, (w i r + w r i) * Dimers.Z w ((S.erase i).erase r) ≤
      (∑ r ∈ Sij, A i r) * ((1 + ∑ l ∈ Sij, A j l) * Dimers.Z w Sij) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
    exact mul_le_mul (hA i r hri.symm) (hSir_le r hr) (Dimers.Z_pos hn _).le (hA_nn i r hri.symm)
  have hedge : (w i j + w j i) * Dimers.Z w Sij ≤ A i j * Dimers.Z w Sij :=
    mul_le_mul_of_nonneg_right (hA i j hij) hZ_nn
  change Dimers.Z w (S.erase i) + ((w i j + w j i) * Dimers.Z w Sij +
      ∑ r ∈ Sij, (w i r + w r i) * Dimers.Z w ((S.erase i).erase r)) ≤ _
  linarith [hSi_le, hedge, hrest,
    show (1 + ∑ l ∈ Sij, A j l) * Dimers.Z w Sij + A i j * Dimers.Z w Sij +
      (∑ r ∈ Sij, A i r) * ((1 + ∑ l ∈ Sij, A j l) * Dimers.Z w Sij) =
      ((1 + ∑ r ∈ Sij, A i r) * (1 + ∑ l ∈ Sij, A j l) + A i j) * Dimers.Z w Sij by ring]

theorem Z_add_edge (w : Dimers.Weights I) {S : Finset I} {i j : I}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (Δ : ℝ) :
    let E : Dimers.Weights I := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then Δ else 0
    Dimers.Z (w + E) S = Dimers.Z w S + 2 * Δ * Dimers.Z w ((S.erase i).erase j) := by
  intro E
  have hstar : Dimers.starAt i E := by
    intro a b ha hb
    have hfalse : ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by tauto
    simp [E, hfalse]
  rw [Dimers.star_change hstar w S]
  congr 1
  have hj_Si : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hsplit : Dimers.sumEdge S (fun a b => E a b * Dimers.Z w ((S.erase a).erase b)) =
      (∑ b ∈ S.erase i, E i b * Dimers.Z w ((S.erase i).erase b)) +
      (∑ b ∈ S.erase j, E j b * Dimers.Z w ((S.erase j).erase b)) +
      ∑ a ∈ (S.erase i).erase j, ∑ b ∈ S.erase a, E a b * Dimers.Z w ((S.erase a).erase b) := by
    unfold Dimers.sumEdge
    rw [← Finset.add_sum_erase _ _ hi,
      ← Finset.add_sum_erase (S.erase i) (fun a => ∑ b ∈ S.erase a, E a b * Dimers.Z w ((S.erase a).erase b)) hj_Si,
      ← add_assoc]
  rw [hsplit]
  have h1 : ∑ b ∈ S.erase i, E i b * Dimers.Z w ((S.erase i).erase b) =
      Δ * Dimers.Z w ((S.erase i).erase j) := by
    rw [Finset.sum_eq_single j]
    · simp [E]
    · intro b _ hbj; simp [E, hbj, hij]
    · intro hm; exact absurd hj_Si hm
  have h2 : ∑ b ∈ S.erase j, E j b * Dimers.Z w ((S.erase j).erase b) =
      Δ * Dimers.Z w ((S.erase i).erase j) := by
    have hi_Sj : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
    rw [Finset.sum_eq_single i]
    · simp [E, Finset.erase_right_comm]
    · intro b _ hbi; simp [E, hbi, hij.symm]
    · intro hm; exact absurd hi_Sj hm
  have h3 : ∑ a ∈ (S.erase i).erase j, ∑ b ∈ S.erase a, E a b * Dimers.Z w ((S.erase a).erase b) = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
    have hfalse : ¬ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by tauto
    simp [E, hfalse]
  rw [h1, h2, h3, add_zero]; ring

theorem log_one_add_ge {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1 : 0 < 1 + u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have h2 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1.ne']; ring
  linarith

/-- Stage 1 lower bound on `log (Dimers.Z (A / 2) univ)`. -/
theorem log_Z_stage1 {A : I → I → ℝ} (hs : ∀ i j, A i j = A j i)
    (hn : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 0) :
    let rowSum (i : I) := ∑ j : I, A i j
    let D (i j : I) := rowSum i + rowSum j - A i j
    (1 / 2) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        (if A i j = 0 then 0 else A i j / D i j * Real.log (1 + D i j)) ≤
      Real.log (Dimers.Z (fun i j => A i j / 2) Finset.univ) := by
  intro rowSum D
  let w : Dimers.Weights I := fun i j => A i j / 2
  have hw_nn : ∀ a b, a ≠ b → 0 ≤ w a b := fun a b _ => div_nonneg (hn a b) (by norm_num)
  have hD_ge (i j : I) (hij : i ≠ j) : A i j ≤ D i j := by
    have hri : A i j ≤ rowSum i :=
      Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ j)
    have hrj : A i j ≤ rowSum j := by
      rw [hs i j]
      exact Finset.single_le_sum (fun k _ => hn j k) (Finset.mem_univ i)
    dsimp only [D]; linarith
  have hD_nn (i j : I) (hij : i ≠ j) : 0 ≤ D i j := (hn i j).trans (hD_ge i j hij)
  let Zs (s : ℝ) : ℝ := Dimers.Z (fun a b => s * w a b) Finset.univ
  have hZs_pos {s : ℝ} (hs0 : 0 ≤ s) : 0 < Zs s :=
    Dimers.Z_pos (fun a b hab => mul_nonneg hs0 (hw_nn a b hab)) Finset.univ
  let rhs (s : ℝ) : ℝ := (1 / 2) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
    (if A i j = 0 then 0 else A i j / D i j * Real.log (1 + s * D i j))
  let φ (s : ℝ) : ℝ := Real.log (Zs s) - rhs s
  -- Derivative of φ at any s > 0
  have hderiv {s : ℝ} (hs0 : 0 < s) :
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt φ d s := by
    have hZ_deriv : HasDerivAt Zs
        (Dimers.sumEdge Finset.univ (fun a b => w a b *
          Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase a).erase b))) s := by
      refine Dimers.Z_deriv (g := fun t a b => t * w a b) (a := w) (fun a b => ?_) Finset.univ
      simpa using (hasDerivAt_id s).mul_const (w a b)
    have hlog_deriv : HasDerivAt (fun t => Real.log (Zs t))
        (Dimers.sumEdge Finset.univ (fun a b => w a b *
          Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase a).erase b)) / Zs s) s :=
      hZ_deriv.log (hZs_pos hs0.le).ne'
    have hrhs_deriv : HasDerivAt rhs
        ((1 / 2) * ∑ i : I, ∑ j ∈ Finset.univ.erase i, A i j / (1 + s * D i j)) s := by
      unfold rhs
      refine HasDerivAt.const_mul (1 / 2) ?_
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hA0 : A i j = 0
      · simp only [hA0, ite_true, zero_div]
        exact hasDerivAt_const s 0
      · simp only [hA0, ite_false]
        have hA_pos : 0 < A i j := lt_of_le_of_ne (hn i j) (Ne.symm hA0)
        have hD_pos : 0 < D i j := hA_pos.trans_le (hD_ge i j hij)
        have h1sD : 0 < 1 + s * D i j := by positivity
        have hlin : HasDerivAt (fun t : ℝ => 1 + t * D i j) (D i j) s := by
          simpa using ((hasDerivAt_id s).mul_const (D i j)).const_add 1
        have hlog := (hlin.log h1sD.ne').const_mul (A i j / D i j)
        convert hlog using 1
        field_simp [hD_pos.ne', h1sD.ne']
    refine ⟨_, ?_, hlog_deriv.sub hrhs_deriv⟩
    -- Prove derivative ≥ 0 via Cauchy-Schwarz (Jensen on u/(1+u))
    have hsw_nn : ∀ a b, a ≠ b → 0 ≤ s * w a b := fun a b hab => mul_nonneg hs0.le (hw_nn a b hab)
    have hsum_split :
        Dimers.sumEdge Finset.univ (fun a b => w a b *
          Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase a).erase b)) / Zs s =
        (1 / 2) * ∑ i : I,
          (∑ j ∈ Finset.univ.erase i, A i j *
            Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase i).erase j)) / Zs s := by
      unfold Dimers.sumEdge
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]; ring
    rw [hsum_split, ← mul_sub]
    refine mul_nonneg (by norm_num) ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    -- Show ∑ j ≠ i, A i j / (1 + s * D i j) ≤ (∑ j ≠ i, A i j * Z_{-i-j}) / Z
    rw [sub_nonneg]
    by_cases hrow0 : rowSum i = 0
    · have hAj0 (j : I) : A i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hn i k).mp hrow0 j (Finset.mem_univ j)
      simp [hAj0]
    have hrow_pos : 0 < rowSum i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ => hn i k) (Ne.symm hrow0)
    let Z_full := Zs s
    let Z_i := Dimers.Z (fun x y => s * w x y) (Finset.univ.erase i)
    let num_i := ∑ j ∈ Finset.univ.erase i,
      s * A i j * Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase i).erase j)
    have hZ_exp : Z_full = Z_i + num_i := by
      have h := Z_expand_at (fun x y => s * w x y) (Finset.mem_univ i)
      refine h.trans (congrArg (Z_i + ·) (Finset.sum_congr rfl fun j _ => ?_))
      dsimp only [w]; rw [hs j i]; ring
    have hZi_pos : 0 < Z_i := Dimers.Z_pos hsw_nn (Finset.univ.erase i)
    have hZfull_pos : 0 < Z_full := hZs_pos hs0.le
    -- Step A: num_i / Z_i ≥ X := ∑ j ≠ i, s * A i j / (1 + s * (rowSum j - A i j))
    let X : ℝ := ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * (rowSum j - A i j))
    have hX_le : X ≤ num_i / Z_i := by
      dsimp only [X, num_i]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hj_Si : j ∈ Finset.univ.erase i := hj
      have hZj := Z_expand_le hsw_nn hj_Si
      have hsum_j : ∑ k ∈ (Finset.univ.erase i).erase j, (s * w j k + s * w k j) =
          s * (rowSum j - A i j) := by
        have h1 : ∀ k, s * w j k + s * w k j = s * A j k := fun k => by
          dsimp only [w]; rw [hs k j]; ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        have hi_Sj : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [Finset.erase_right_comm]
        have h2 : ∑ k ∈ Finset.univ.erase j, A j k = rowSum j := by
          dsimp only [rowSum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hd j, zero_add]
        have h3 := Finset.add_sum_erase _ (fun k => A j k) hi_Sj
        rw [hs j i] at h3
        linarith
      rw [hsum_j] at hZj
      have hrow_ge : A i j ≤ rowSum j := by
        rw [hs i j]; exact Finset.single_le_sum (fun k _ => hn j k) (Finset.mem_univ i)
      have hden_pos : 0 < 1 + s * (rowSum j - A i j) := by nlinarith
      rw [div_le_div_iff₀ hden_pos hZi_pos]
      have hmul := mul_le_mul_of_nonneg_left hZj (mul_nonneg hs0.le (hn i j))
      linarith
    have hX_nn : 0 ≤ X := Finset.sum_nonneg fun j hj => by
      have hrow_ge : A i j ≤ rowSum j := by
        rw [hs i j]; exact Finset.single_le_sum (fun k _ => hn j k) (Finset.mem_univ i)
      exact div_nonneg (mul_nonneg hs0.le (hn i j)) (by nlinarith)
    -- Step B: X / (1 + X) ≤ num_i / Z_full
    have hmono_X : X / (1 + X) ≤ num_i / Z_full := by
      have h1 : num_i / Z_full = (num_i / Z_i) / (1 + num_i / Z_i) := by
        rw [hZ_exp]; field_simp [hZi_pos.ne', (show 0 < Z_i + num_i by linarith).ne']
      rw [h1, div_le_div_iff₀ (by linarith) (by
        have : 0 ≤ num_i / Z_i := hX_nn.trans hX_le; linarith)]
      linarith
    -- Step C: Cauchy-Schwarz gives ∑ j ≠ i, s * A i j / (1 + s * D i j) ≤ X / (1 + X)
    have hCS : ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * D i j) ≤ X / (1 + X) := by
      have hsum_Ai : ∑ j ∈ Finset.univ.erase i, A i j = rowSum i := by
        dsimp only [rowSum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd i, zero_add]
      have hden_pos (j : I) (hj : j ∈ Finset.univ.erase i) :
          0 < 1 + s * (rowSum j - A i j) := by
        have hrow_ge : A i j ≤ rowSum j := by
          rw [hs i j]; exact Finset.single_le_sum (fun k _ => hn j k) (Finset.mem_univ i)
        nlinarith
      have hD_pos' (j : I) (hj : j ∈ Finset.univ.erase i) : 0 < 1 + s * D i j := by
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        nlinarith [hD_nn i j hij]
      -- Let a_j = √(A i j / (1 + s D i j) * (1 + s(rowSum j - A i j))), b_j = √(A i j * (1 + s D i j) / (1 + s(rowSum j - A i j)))
      let f1 (j : I) : ℝ := √(A i j * (1 + s * (rowSum j - A i j)) / (1 + s * D i j))
      let f2 (j : I) : ℝ := √(A i j * (1 + s * D i j) / (1 + s * (rowSum j - A i j)))
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) f1 f2
      have hprod (j : I) (hj : j ∈ Finset.univ.erase i) : f1 j * f2 j = A i j := by
        dsimp only [f1, f2]
        have hnn1 : 0 ≤ A i j * (1 + s * (rowSum j - A i j)) / (1 + s * D i j) :=
          div_nonneg (mul_nonneg (hn i j) (hden_pos j hj).le) (hD_pos' j hj).le
        rw [← sqrt_mul hnn1]
        have heq : (A i j * (1 + s * (rowSum j - A i j)) / (1 + s * D i j)) *
            (A i j * (1 + s * D i j) / (1 + s * (rowSum j - A i j))) = A i j ^ 2 := by
          field_simp [(hden_pos j hj).ne', (hD_pos' j hj).ne']
        rw [heq, sqrt_sq (hn i j)]
      have hsum1 : ∑ j ∈ Finset.univ.erase i, f1 j ^ 2 =
          rowSum i - rowSum i * ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * D i j) := by
        rw [Finset.mul_sum]
        nth_rw 1 [← hsum_Ai]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only [f1]
        rw [sq_sqrt (div_nonneg (mul_nonneg (hn i j) (hden_pos j hj).le) (hD_pos' j hj).le)]
        have hD_eq : D i j = rowSum i + (rowSum j - A i j) := by dsimp only [D]; ring
        rw [hD_eq]; field_simp [(show 1 + s * (rowSum i + (rowSum j - A i j)) ≠ 0 by
          rw [← hD_eq]; exact (hD_pos' j hj).ne')]; ring
      have hsum2 : ∑ j ∈ Finset.univ.erase i, f2 j ^ 2 = rowSum i * (1 + X) := by
        dsimp only [X]
        rw [mul_add, mul_one, Finset.mul_sum]
        nth_rw 1 [← hsum_Ai]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only [f2]
        rw [sq_sqrt (div_nonneg (mul_nonneg (hn i j) (hD_pos' j hj).le) (hden_pos j hj).le)]
        have hD_eq : D i j = rowSum i + (rowSum j - A i j) := by dsimp only [D]; ring
        rw [hD_eq]; field_simp [(hden_pos j hj).ne']; ring
      have hleft : ∑ j ∈ Finset.univ.erase i, f1 j * f2 j = rowSum i := by
        rw [Finset.sum_congr rfl hprod, hsum_Ai]
      rw [hleft, hsum1, hsum2] at hsq
      -- rowSum i ^ 2 ≤ rowSum i * (1 - S) * (rowSum i * (1 + X))
      have hdiv_row : 1 ≤ (1 - ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * D i j)) * (1 + X) := by
        have hsq_pos : 0 < rowSum i ^ 2 := sq_pos_of_pos hrow_pos
        have hrhs_eq :
            (rowSum i - rowSum i * ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * D i j)) *
              (rowSum i * (1 + X)) =
            rowSum i ^ 2 * ((1 - ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * D i j)) * (1 + X)) := by
          ring
        rw [hrhs_eq] at hsq
        nlinarith
      rw [le_div_iff₀ (by linarith)]
      linarith
    -- Divide hCS.trans hmono_X by s > 0
    have hmul_s : s * ∑ j ∈ Finset.univ.erase i, A i j / (1 + s * D i j) ≤
        s * ((∑ j ∈ Finset.univ.erase i, A i j *
          Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase i).erase j)) / Z_full) := by
      have hl : s * ∑ j ∈ Finset.univ.erase i, A i j / (1 + s * D i j) =
          ∑ j ∈ Finset.univ.erase i, s * A i j / (1 + s * D i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hr : s * ((∑ j ∈ Finset.univ.erase i, A i j *
            Dimers.Z (fun x y => s * w x y) ((Finset.univ.erase i).erase j)) / Z_full) =
          num_i / Z_full := by
        dsimp only [num_i]
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hl, hr]
      exact hCS.trans hmono_X
    exact le_of_mul_le_mul_left hmul_s hs0
  -- Apply monotoneOn_of_deriv_nonneg on [0, 1]
  have hcont_Zs : Continuous Zs := by
    have hmap : Continuous (fun s : ℝ => (fun a b : I => s * w a b)) :=
      continuous_pi fun a => continuous_pi fun b => continuous_id.mul continuous_const
    exact (Dimers.Z_cont Finset.univ).comp hmap
  have hcont_log : ContinuousOn (fun s => Real.log (Zs s)) (Icc 0 1) :=
    fun s hs => (hcont_Zs.continuousAt.log (hZs_pos hs.1).ne').continuousWithinAt
  have hcont_rhs : ContinuousOn rhs (Icc 0 1) := by
    unfold rhs
    refine ContinuousOn.mul continuousOn_const ?_
    have hsum : ∀ (S : Finset I), ContinuousOn (fun s : ℝ => ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i,
        if A i j = 0 then 0 else A i j / D i j * Real.log (1 + s * D i j)) (Icc 0 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine ContinuousOn.add ?_ ih
        have hinner : ∀ (T : Finset I), (∀ j ∈ T, a ≠ j) →
            ContinuousOn (fun s : ℝ => ∑ j ∈ T,
              if A a j = 0 then 0 else A a j / D a j * Real.log (1 + s * D a j)) (Icc 0 1) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert b T hb ihT =>
            simp_rw [Finset.sum_insert hb]
            refine ContinuousOn.add ?_ (ihT fun j hj => hT j (Finset.mem_insert_of_mem hj))
            by_cases hA0 : A a b = 0
            · simp only [hA0, ite_true]; exact continuousOn_const
            · simp only [hA0, ite_false]
              refine ContinuousOn.mul continuousOn_const ?_
              intro s hs
              have hpos : 0 < 1 + s * D a b := by
                have := hD_nn a b (hT b (Finset.mem_insert_self b T))
                nlinarith [hs.1]
              exact (((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.log
                hpos.ne')).continuousWithinAt
        exact hinner _ fun j hj => (Finset.mem_erase.mp hj).1.symm
    exact hsum Finset.univ
  have hcont : ContinuousOn φ (Icc 0 1) := hcont_log.sub hcont_rhs
  have hdiff : DifferentiableOn ℝ φ (interior (Icc 0 1)) := by
    rw [interior_Icc]
    intro s hs
    obtain ⟨_, _, hd⟩ := hderiv hs.1
    exact hd.differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn φ (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff fun s hs => by
      rw [interior_Icc] at hs
      obtain ⟨d, hd0, hds⟩ := hderiv hs.1
      rw [hds.deriv]; exact hd0
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, Zs, rhs]
    have h0w : (fun a b : I => (0 : ℝ) * w a b) = 0 := by funext a b; simp
    rw [h0w, Dimers.Z_zero, Real.log_one]
    simp
  have hφ1 : φ 1 = Real.log (Dimers.Z w Finset.univ) -
      (1 / 2) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        (if A i j = 0 then 0 else A i j / D i j * Real.log (1 + D i j)) := by
    dsimp only [φ, Zs, rhs]
    simp only [one_mul]
  linarith

end DimerLog

section Stage2AndCombined
variable {b : ℕ}

/-- Stage 2: raise unordered edge coefficients from `k0` to `k i j` in increasing order of `k`. -/
theorem log_Z_stage2 {p k : Fin b → Fin b → ℝ} {k0 : ℝ}
    (hp_sym : ∀ i j, p i j = p j i) (hp_nn : ∀ i j, 0 ≤ p i j) (hp_diag : ∀ i, p i i = 0)
    (hk_sym : ∀ i j, k i j = k j i) (hk0 : 0 ≤ k0) (hk_ge : ∀ i j, i ≠ j → k0 ≤ k i j) :
    let e (i : Fin b) := ∑ r : Fin b, p i r
    let v (i j : Fin b) := (e i - p i j) + (e j - p i j)
    Real.log (Dimers.Z (fun i j => k0 * p i j) Finset.univ) +
      ∑ i : Fin b, ∑ j : Fin b, (if i < j then
        2 * (k i j - k0) * p i j / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j) else 0) ≤
      Real.log (Dimers.Z (fun i j => k i j * p i j) Finset.univ) := by
  intro e v
  let allEdges : Finset (Fin b × Fin b) := Finset.univ.filter fun q => q.1 < q.2
  let wOf (S : Finset (Fin b × Fin b)) : Dimers.Weights (Fin b) := fun a b =>
    if (a, b) ∈ S ∨ (b, a) ∈ S then k a b * p a b else k0 * p a b
  let gain (q : Fin b × Fin b) : ℝ :=
    2 * (k q.1 q.2 - k0) * p q.1 q.2 / ((1 + k q.1 q.2 * v q.1 q.2) ^ 2 + 2 * k q.1 q.2 * p q.1 q.2)
  have hind : ∀ n : ℕ, ∀ S : Finset (Fin b × Fin b),
      S ⊆ allEdges → S.card = n →
      Real.log (Dimers.Z (fun i j => k0 * p i j) Finset.univ) + ∑ q ∈ S, gain q ≤
        Real.log (Dimers.Z (wOf S) Finset.univ) := by
    intro n
    induction n with
    | zero =>
      intro S _ hcard
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      have hw : wOf ∅ = fun i j => k0 * p i j := by funext a b; simp [wOf]
      rw [hw, Finset.sum_empty, add_zero]
    | succ n ih =>
      intro S hSub hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hqS, hqmax⟩ := Finset.exists_max_image S (fun r => k r.1 r.2) hne
      let S' := S.erase q
      have hSub' : S' ⊆ allEdges := (Finset.erase_subset q S).trans hSub
      have hcard' : S'.card = n := by
        have h1 := Finset.card_erase_of_mem hqS
        dsimp only [S']; omega
      have hIH := ih S' hSub' hcard'
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (hSub hqS)).2
      have hq_ne : q.1 ≠ q.2 := ne_of_lt hq_lt
      have hk_nn : 0 ≤ k q.1 q.2 := hk0.trans (hk_ge q.1 q.2 hq_ne)
      have hΔ_nn : 0 ≤ (k q.1 q.2 - k0) * p q.1 q.2 :=
        mul_nonneg (sub_nonneg.mpr (hk_ge q.1 q.2 hq_ne)) (hp_nn q.1 q.2)
      -- Show wOf S = wOf S' + E
      let Δ := (k q.1 q.2 - k0) * p q.1 q.2
      let E : Dimers.Weights (Fin b) := fun a b =>
        if (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1) then Δ else 0
      have hw_step : wOf S = wOf S' + E := by
        funext a b
        dsimp only [wOf, E, Pi.add_apply, S', Δ]
        by_cases h1 : (a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1)
        · have hinS : (a, b) ∈ S ∨ (b, a) ∈ S := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl hqS
            · exact Or.inr hqS
          have hnotS' : ¬ ((a, b) ∈ S.erase q ∨ (b, a) ∈ S.erase q) := by
            rintro (h | h)
            · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (Finset.mem_erase.mp h).1 rfl
              · have hlt := (Finset.mem_filter.mp (hSub (Finset.mem_of_mem_erase h))).2
                exact lt_asymm hq_lt hlt
            · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have hlt := (Finset.mem_filter.mp (hSub (Finset.mem_of_mem_erase h))).2
                exact lt_asymm hq_lt hlt
              · exact (Finset.mem_erase.mp h).1 rfl
          rw [ite_eq_left hinS, ite_eq_right hnotS', ite_eq_left h1]
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · ring
          · rw [hk_sym q.2 q.1, hp_sym q.2 q.1]; ring
        · have heq : ((a, b) ∈ S ∨ (b, a) ∈ S) ↔ ((a, b) ∈ S.erase q ∨ (b, a) ∈ S.erase q) := by
            simp only [Finset.mem_erase]
            constructor
            · rintro (h | h)
              · exact Or.inl ⟨fun e => h1 (Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩), h⟩
              · exact Or.inr ⟨fun e => h1 (Or.inr ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩), h⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩)
              · exact Or.inl h
              · exact Or.inr h
          rw [ite_eq_right h1, add_zero]
          by_cases hmem : (a, b) ∈ S ∨ (b, a) ∈ S
          · rw [ite_eq_left hmem, ite_eq_left (heq.mp hmem)]
          · rw [ite_eq_right hmem, ite_eq_right (mt heq.mpr hmem)]
      have hwS'_nn : ∀ a b, a ≠ b → 0 ≤ wOf S' a b := fun a b hab => by
        dsimp only [wOf]
        split_ifs
        · exact mul_nonneg (hk0.trans (hk_ge a b hab)) (hp_nn a b)
        · exact mul_nonneg hk0 (hp_nn a b)
      have hwS_nn : ∀ a b, a ≠ b → 0 ≤ wOf S a b := fun a b hab => by
        dsimp only [wOf]
        split_ifs
        · exact mul_nonneg (hk0.trans (hk_ge a b hab)) (hp_nn a b)
        · exact mul_nonneg hk0 (hp_nn a b)
      -- Z (wOf S) univ = Z (wOf S') univ + 2 * Δ * Z (wOf S') ((univ.erase q.1).erase q.2)
      have hZ_add := Z_add_edge (wOf S') (Finset.mem_univ q.1) (Finset.mem_univ q.2) hq_ne Δ
      dsimp only at hZ_add
      rw [← hw_step] at hZ_add
      have hZ_sub_eq : Dimers.Z (wOf S') ((Finset.univ.erase q.1).erase q.2) =
          Dimers.Z (wOf S) ((Finset.univ.erase q.1).erase q.2) := by
        refine Dimers.raw_eq (fun a ha b hb _ => ?_) _
        have ha1 : a ≠ q.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1
        have ha2 : a ≠ q.2 := (Finset.mem_erase.mp ha).1
        rw [hw_step]
        have hf : ¬ ((a = q.1 ∧ b = q.2) ∨ (a = q.2 ∧ b = q.1)) := by tauto
        simp [E, hf]
      have hZ'_pos : 0 < Dimers.Z (wOf S') Finset.univ := Dimers.Z_pos hwS'_nn _
      have hZ_pos : 0 < Dimers.Z (wOf S) Finset.univ := Dimers.Z_pos hwS_nn _
      have hZsub_pos : 0 < Dimers.Z (wOf S) ((Finset.univ.erase q.1).erase q.2) :=
        Dimers.Z_pos hwS_nn _
      -- Bound Z (wOf S) univ / Z (wOf S) ((univ.erase q.1).erase q.2)
      have hA_bd (a b : Fin b) (hab : a ≠ b) :
          wOf S a b + wOf S b a ≤ 2 * k q.1 q.2 * p a b := by
        have h1 : wOf S a b ≤ k q.1 q.2 * p a b := by
          dsimp only [wOf]
          split_ifs with hm
          · rcases hm with h | h
            · exact mul_le_mul_of_nonneg_right (hqmax (a, b) h) (hp_nn a b)
            · rw [hk_sym a b]
              exact mul_le_mul_of_nonneg_right (hqmax (b, a) h) (hp_nn a b)
          · exact mul_le_mul_of_nonneg_right (hk_ge q.1 q.2 hq_ne) (hp_nn a b)
        have h2 : wOf S b a ≤ k q.1 q.2 * p a b := by
          rw [hp_sym a b]
          dsimp only [wOf]
          split_ifs with hm
          · rcases hm with h | h
            · exact mul_le_mul_of_nonneg_right (hqmax (b, a) h) (hp_nn b a)
            · rw [hk_sym b a]
              exact mul_le_mul_of_nonneg_right (hqmax (a, b) h) (hp_nn b a)
          · exact mul_le_mul_of_nonneg_right (hk_ge q.1 q.2 hq_ne) (hp_nn b a)
        linarith
      have hZ_two := Z_expand_two_le hwS_nn hA_bd
        (Finset.mem_univ q.1) (Finset.mem_univ q.2) hq_ne
      -- Simplify ∑ r ∈ (univ.erase q.1).erase q.2, 2 * k q.1 q.2 * p q.1 r = 2 * k q.1 q.2 * (e q.1 - p q.1 q.2)
      have hsum_x : ∑ r ∈ (Finset.univ.erase q.1).erase q.2, 2 * k q.1 q.2 * p q.1 r =
          2 * k q.1 q.2 * (e q.1 - p q.1 q.2) := by
        rw [← Finset.mul_sum]
        congr 1
        have h2_mem : q.2 ∈ Finset.univ.erase q.1 := Finset.mem_erase.mpr ⟨hq_ne.symm, Finset.mem_univ _⟩
        have h1 := Finset.add_sum_erase _ (fun r => p q.1 r) (Finset.mem_univ q.1)
        have h2 := Finset.add_sum_erase _ (fun r => p q.1 r) h2_mem
        rw [hp_diag q.1, zero_add] at h1
        dsimp only [e]; linarith
      have hsum_y : ∑ l ∈ (Finset.univ.erase q.1).erase q.2, 2 * k q.1 q.2 * p q.2 l =
          2 * k q.1 q.2 * (e q.2 - p q.1 q.2) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.erase_right_comm]
        have h1_mem : q.1 ∈ Finset.univ.erase q.2 := Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ _⟩
        have h1 := Finset.add_sum_erase _ (fun l => p q.2 l) (Finset.mem_univ q.2)
        have h2 := Finset.add_sum_erase _ (fun l => p q.2 l) h1_mem
        rw [hp_diag q.2, zero_add] at h1
        rw [hp_sym q.2 q.1] at h2
        dsimp only [e]; linarith
      dsimp only at hZ_two
      rw [hsum_x, hsum_y] at hZ_two
      have hamgm :
          (1 + 2 * k q.1 q.2 * (e q.1 - p q.1 q.2)) * (1 + 2 * k q.1 q.2 * (e q.2 - p q.1 q.2)) ≤
          (1 + k q.1 q.2 * v q.1 q.2) ^ 2 := by
        dsimp only [v]
        nlinarith [sq_nonneg (k q.1 q.2 * ((e q.1 - p q.1 q.2) - (e q.2 - p q.1 q.2)))]
      have hZ_bound : Dimers.Z (wOf S) Finset.univ ≤
          ((1 + k q.1 q.2 * v q.1 q.2) ^ 2 + 2 * k q.1 q.2 * p q.1 q.2) *
            Dimers.Z (wOf S) ((Finset.univ.erase q.1).erase q.2) :=
        hZ_two.trans (mul_le_mul_of_nonneg_right (by linarith) hZsub_pos.le)
      -- Log step: log(Z(wOf S)) - log(Z(wOf S')) = log(1 + u) ≥ u/(1+u) ≥ gain q
      let u := 2 * Δ * Dimers.Z (wOf S) ((Finset.univ.erase q.1).erase q.2) /
        Dimers.Z (wOf S') Finset.univ
      have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hZsub_pos.le) hZ'_pos.le
      have h1u : 1 + u = Dimers.Z (wOf S) Finset.univ / Dimers.Z (wOf S') Finset.univ := by
        dsimp only [u]
        rw [hZ_add, hZ_sub_eq]
        field_simp [hZ'_pos.ne']
      have hlog_step : u / (1 + u) ≤
          Real.log (Dimers.Z (wOf S) Finset.univ) - Real.log (Dimers.Z (wOf S') Finset.univ) := by
        have h := log_one_add_ge hu_nn
        have hlog : Real.log (1 + u) =
            Real.log (Dimers.Z (wOf S) Finset.univ) - Real.log (Dimers.Z (wOf S') Finset.univ) := by
          rw [h1u, Real.log_div hZ_pos.ne' hZ'_pos.ne']
        rwa [hlog] at h
      have hu_eq : u / (1 + u) =
          2 * Δ * Dimers.Z (wOf S) ((Finset.univ.erase q.1).erase q.2) /
            Dimers.Z (wOf S) Finset.univ := by
        dsimp only [u]
        rw [h1u]; field_simp [hZ'_pos.ne', hZ_pos.ne']
      have hden_pos : 0 < (1 + k q.1 q.2 * v q.1 q.2) ^ 2 + 2 * k q.1 q.2 * p q.1 q.2 := by
        have hv_nn : 0 ≤ v q.1 q.2 := by
          dsimp only [v, e]
          have h1 : p q.1 q.2 ≤ ∑ r : Fin b, p q.1 r :=
            Finset.single_le_sum (fun r _ => hp_nn q.1 r) (Finset.mem_univ q.2)
          have h2 : p q.1 q.2 ≤ ∑ r : Fin b, p q.2 r := by
            rw [hp_sym q.1 q.2]
            exact Finset.single_le_sum (fun r _ => hp_nn q.2 r) (Finset.mem_univ q.1)
          linarith
        nlinarith [mul_nonneg hk_nn hv_nn, mul_nonneg hk_nn (hp_nn q.1 q.2)]
      have hgain_le : gain q ≤ u / (1 + u) := by
        rw [hu_eq]
        dsimp only [gain, Δ]
        rw [div_le_div_iff₀ hden_pos hZ_pos]
        have hmul := mul_le_mul_of_nonneg_left hZ_bound (show 0 ≤ 2 * (k q.1 q.2 - k0) * p q.1 q.2 by
          linarith)
        linarith
      have hsum_S : ∑ r ∈ S, gain r = gain q + ∑ r ∈ S', gain r :=
        (Finset.add_sum_erase S gain hqS).symm
      rw [hsum_S]
      linarith
  have hall := hind allEdges.card allEdges (Finset.Subset.refl _) rfl
  have hw_all : wOf allEdges = fun i j => k i j * p i j := by
    funext x y
    dsimp only [wOf, allEdges]
    rcases lt_trichotomy x y with h | rfl | h
    · have hm : (x, y) ∈ Finset.univ.filter (fun q : Fin b × Fin b => q.1 < q.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [ite_eq_left (Or.inl hm)]
    · simp [hp_diag]
    · have hm : (y, x) ∈ Finset.univ.filter (fun q : Fin b × Fin b => q.1 < q.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [ite_eq_left (Or.inr hm)]
  rw [hw_all] at hall
  have hsum_eq : ∑ q ∈ allEdges, gain q =
      ∑ i : Fin b, ∑ j : Fin b, (if i < j then
        2 * (k i j - k0) * p i j / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j) else 0) := by
    dsimp only [allEdges, gain]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [← hsum_eq]
  exact hall

/-- Combined (aA.8) lower bound on `log R` for normalized packet ratio `R`. -/
theorem log_matching_bound {d : ℕ} (X : Lists d 4 b) (hu : ∀ r, (Xᴴ * X) r r = 1)
    (P : Fin b → PairCov.Trial d)
    (hP : ∀ i, (P i).T = (packetP (Xᴴ * X) i)⁻¹ • Marginal.density (packet X i))
    (hf : ∀ i, few (P i).t)
    {p k : Fin b → Fin b → ℝ} {k0 : ℝ}
    (hp_sym : ∀ i j, p i j = p j i) (hp_nn : ∀ i j, 0 ≤ p i j) (hp_diag : ∀ i, p i i = 0)
    (hk_sym : ∀ i j, k i j = k j i) (hk0 : 0 < k0) (hk_ge : ∀ i j, i ≠ j → k0 ≤ k i j)
    (hK_ge : ∀ i j, i ≠ j → 2 * k i j * p i j ≤ kernelK P i j) :
    let R := packetValue (Xᴴ * X) Finset.univ / ∏ i : Fin b, packetP (Xᴴ * X) i
    let e (i : Fin b) := ∑ r : Fin b, p i r
    let v (i j : Fin b) := (e i - p i j) + (e j - p i j)
    ∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
      p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (2 * (v i j + p i j)) +
        (k i j - k0) / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j)) else 0) ≤
      Real.log R := by
  intro R e v
  have hA_psd := posSemidef_conjTranspose_mul_self X
  have hp_pos (i : Fin b) : 0 < packetP (Xᴴ * X) i := by
    have hq : packetQ (Xᴴ * X) i = 1 := by simp [packetQ, block, hu]
    exact zero_lt_one.trans_le (hq ▸ (packet_sandwich hA_psd i).2)
  have hR_ge_one : 1 ≤ R := by
    dsimp only [R]
    rw [one_le_div (Finset.prod_pos fun i _ => hp_pos i)]
    exact value_product hA_psd Finset.univ
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hmatch := matching_bound X hp_pos P hP hf Finset.univ
  have hmono : Dimers.Z (fun i j => k i j * p i j) Finset.univ ≤
      Dimers.Z (fun i j => kernelK P i j / 2) Finset.univ :=
    Dimers.Z_mono (fun i j hij => mul_nonneg (hk0.le.trans (hk_ge i j hij)) (hp_nn i j))
      (fun i j hij => by linarith [hK_ge i j hij]) Finset.univ
  have hZ_le_R2 : Dimers.Z (fun i j => k i j * p i j) Finset.univ ≤ R ^ 2 :=
    hmono.trans hmatch
  have hZ1_pos : 0 < Dimers.Z (fun i j => k i j * p i j) Finset.univ :=
    Dimers.Z_pos (fun i j hij => mul_nonneg (hk0.le.trans (hk_ge i j hij)) (hp_nn i j)) Finset.univ
  have hlog_R2 : Real.log (Dimers.Z (fun i j => k i j * p i j) Finset.univ) ≤ 2 * Real.log R := by
    have h := Real.log_le_log hZ1_pos hZ_le_R2
    rw [Real.log_pow] at h
    simpa using h
  -- Stage 1 with A i j = 2 * k0 * p i j
  let A (i j : Fin b) : ℝ := 2 * k0 * p i j
  have hA_sym : ∀ i j, A i j = A j i := fun i j => by dsimp only [A]; rw [hp_sym i j]
  have hA_nn : ∀ i j, 0 ≤ A i j := fun i j => mul_nonneg (by linarith) (hp_nn i j)
  have hA_diag : ∀ i, A i i = 0 := fun i => by dsimp only [A]; rw [hp_diag i, mul_zero]
  have hstage1 := log_Z_stage1 hA_sym hA_nn hA_diag
  have hw0_eq : (fun i j => A i j / 2) = (fun i j => k0 * p i j) := by
    funext i j; dsimp only [A]; ring
  rw [hw0_eq] at hstage1
  have hstage2 := log_Z_stage2 hp_sym hp_nn hp_diag hk_sym hk0.le hk_ge
  -- Rewrite Stage 1 sum into ordered pairs i < j with 0 < p i j
  have hS1_eq :
      (1 / 2) * ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i,
        (if A i j = 0 then 0 else A i j / ((∑ r, A i r) + (∑ r, A j r) - A i j) *
          Real.log (1 + ((∑ r, A i r) + (∑ r, A j r) - A i j))) =
      ∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
        2 * (p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (2 * (v i j + p i j)))) else 0) := by
    have hD_eq (i j : Fin b) : (∑ r, A i r) + (∑ r, A j r) - A i j = 2 * k0 * (v i j + p i j) := by
      dsimp only [A, v, e]
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hterm (i j : Fin b) :
        (if A i j = 0 then 0 else A i j / ((∑ r, A i r) + (∑ r, A j r) - A i j) *
          Real.log (1 + ((∑ r, A i r) + (∑ r, A j r) - A i j))) =
        (if 0 < p i j then
          p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (v i j + p i j)) else 0) := by
      rw [hD_eq]
      by_cases hp0 : p i j = 0
      · have hA0 : A i j = 0 := by dsimp only [A]; rw [hp0, mul_zero]
        simp [hA0, hp0]
      · have hpos : 0 < p i j := lt_of_le_of_ne (hp_nn i j) (Ne.symm hp0)
        have hA0 : A i j ≠ 0 := by dsimp only [A]; positivity
        rw [ite_eq_right hA0, ite_eq_left hpos]
        dsimp only [A]
        have hvp : 0 < v i j + p i j := by
          dsimp only [v, e]
          have h1 : p i j ≤ ∑ r, p i r := Finset.single_le_sum (fun r _ => hp_nn i r) (Finset.mem_univ j)
          have h2 : p i j ≤ ∑ r, p j r := by
            rw [hp_sym i j]; exact Finset.single_le_sum (fun r _ => hp_nn j r) (Finset.mem_univ i)
          linarith
        field_simp [hk0.ne', hvp.ne']
    let f (i j : Fin b) : ℝ :=
      if 0 < p i j then p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (v i j + p i j)) else 0
    have hf_sym (i j : Fin b) : f i j = f j i := by
      dsimp only [f]
      have hv_sym : v i j = v j i := by dsimp only [v]; rw [hp_sym i j]; ring
      rw [hp_sym i j, hv_sym]
    have hf_diag (i : Fin b) : f i i = 0 := by dsimp only [f]; simp [hp_diag i]
    have hsplit : ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, f i j =
        2 * ∑ i : Fin b, ∑ j : Fin b, if i < j then f i j else 0 := by
      have hfull : ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin b, ∑ j : Fin b, f i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hf_diag i, zero_add]
      rw [hfull]
      have htri : ∑ i : Fin b, ∑ j : Fin b, f i j =
          (∑ i : Fin b, ∑ j : Fin b, if i < j then f i j else 0) +
          (∑ i : Fin b, ∑ j : Fin b, if j < i then f i j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, not_lt.mpr h.le]
        · simp [hf_diag i]
        · simp [h, not_lt.mpr h.le]
      have hswap : ∑ i : Fin b, ∑ j : Fin b, (if j < i then f i j else 0) =
          ∑ i : Fin b, ∑ j : Fin b, (if i < j then f i j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hf_sym j i]
      rw [htri, hswap]; ring
    have hrew : (1 / 2) * ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i,
        (if A i j = 0 then 0 else A i j / ((∑ r, A i r) + (∑ r, A j r) - A i j) *
          Real.log (1 + ((∑ r, A i r) + (∑ r, A j r) - A i j))) =
        (1 / 2) * ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, f i j := by
      congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    rw [hrew, hsplit]
    have hhalf : (1 / 2 : ℝ) * (2 * ∑ i : Fin b, ∑ j : Fin b, if i < j then f i j else 0) =
        ∑ i : Fin b, ∑ j : Fin b, if i < j then f i j else 0 := by ring
    rw [hhalf]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    by_cases h1 : i < j <;> by_cases h2 : 0 < p i j <;> simp [h1, h2]
    field_simp
  have hS2_eq :
      ∑ i : Fin b, ∑ j : Fin b, (if i < j then
        2 * (k i j - k0) * p i j / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j) else 0) =
      ∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
        2 * (p i j * ((k i j - k0) / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j))) else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j
    · by_cases h2 : 0 < p i j
      · simp only [h1, h2, and_self, ite_true]; ring
      · have hp0 : p i j = 0 := le_antisymm (not_lt.mp h2) (hp_nn i j)
        simp [h1, hp0]
    · simp [h1]
  have hcomb :
      2 * ∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
        p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (2 * (v i j + p i j)) +
          (k i j - k0) / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j)) else 0) ≤
      2 * Real.log R := by
    have hsum_comb :
        2 * ∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
          p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (2 * (v i j + p i j)) +
            (k i j - k0) / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j)) else 0) =
        (∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
          2 * (p i j * (Real.log (1 + 2 * k0 * (v i j + p i j)) / (2 * (v i j + p i j)))) else 0)) +
        (∑ i : Fin b, ∑ j : Fin b, (if i < j ∧ 0 < p i j then
          2 * (p i j * ((k i j - k0) / ((1 + k i j * v i j) ^ 2 + 2 * k i j * p i j))) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum_comb, ← hS1_eq, ← hS2_eq]
    linarith
  linarith

end Stage2AndCombined

end Low
end Lieb
