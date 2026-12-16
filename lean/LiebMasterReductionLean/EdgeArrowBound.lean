module

public import LiebMasterReductionLean.EdgeReduction
public import LiebMasterReductionLean.Gibbs

/-!
# Arrow probability bound and edge-probability constraints (Lemma 6.1)

Proves `2 * ∑_{σ : σ i = j} ∏_{k ≠ i} V k (σ k) ≤ V.permanent` for every
symmetric nonnegative matrix `V` with unit diagonal and `i ≠ j`, using the
odd-cycle / matching decomposition and Cauchy--Schwarz, and deduces the arrow
probability bound `h ≤ w / 2` together with all edge probability inequalities
from `TwoEnds.Critical`.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace TwoEnds
open Route Discount

section CyclesAndMatchings

variable {n : ℕ}

private lemma perm_apply_inv (σ : Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x := by simp
private lemma perm_inv_apply (σ : Perm (Fin n)) (x : Fin n) : σ⁻¹ (σ x) = x := by simp

private lemma sum_powerset_filter {n : ℕ} (A : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    ∑ S ∈ A.powerset, f S = ∑ S : Finset (Fin n), if S ⊆ A then f S else 0 := by
  rw [← Finset.sum_filter]
  congr 1; ext S; simp

lemma exists_pos_pow_eq (σ : Perm (Fin n)) (x : Fin n) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = x := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => (σ ^ k.val) x) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · refine ⟨b.val - a.val, by omega, ?_⟩
    have h1 : (σ ^ a.val) ((σ ^ (b.val - a.val)) x) = (σ ^ a.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      exact heq.symm
    exact (σ ^ a.val).injective h1
  · refine ⟨a.val - b.val, by omega, ?_⟩
    have h1 : (σ ^ b.val) ((σ ^ (a.val - b.val)) x) = (σ ^ b.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]
      exact heq
    exact (σ ^ b.val).injective h1

/-- Cycle length of `x` under `σ`. -/
def cycLen (σ : Perm (Fin n)) (x : Fin n) : ℕ :=
  Nat.find (exists_pos_pow_eq σ x)

lemma cycLen_pos (σ : Perm (Fin n)) (x : Fin n) : 0 < cycLen σ x :=
  (Nat.find_spec (exists_pos_pow_eq σ x)).1

lemma pow_cycLen (σ : Perm (Fin n)) (x : Fin n) : (σ ^ cycLen σ x) x = x :=
  (Nat.find_spec (exists_pos_pow_eq σ x)).2

lemma pow_ne_of_lt_cycLen {σ : Perm (Fin n)} {x : Fin n} {k : ℕ}
    (hk0 : 0 < k) (hkl : k < cycLen σ x) : (σ ^ k) x ≠ x := fun h =>
  Nat.find_min (exists_pos_pow_eq σ x) hkl ⟨hk0, h⟩

lemma pow_inj_lt_cycLen {σ : Perm (Fin n)} {x : Fin n} {a b : ℕ}
    (ha : a < cycLen σ x) (hb : b < cycLen σ x) (heq : (σ ^ a) x = (σ ^ b) x) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (σ ^ (b - a)) x = x := by
      apply (σ ^ a).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
      exact heq.symm
    exact pow_ne_of_lt_cycLen (by omega) (by omega) h1
  · have h1 : (σ ^ (a - b)) x = x := by
      apply (σ ^ b).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]
      exact heq
    exact pow_ne_of_lt_cycLen (by omega) (by omega) h1

lemma pow_mod_cycLen (σ : Perm (Fin n)) (x : Fin n) (k : ℕ) :
    (σ ^ k) x = (σ ^ (k % cycLen σ x)) x := by
  have hdiv := (Nat.div_add_mod k (cycLen σ x)).symm
  conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
  suffices ∀ q : ℕ, (σ ^ (cycLen σ x * q)) x = x by
    have hcomm : σ ^ (cycLen σ x * (k / cycLen σ x)) * σ ^ (k % cycLen σ x) =
        σ ^ (k % cycLen σ x) * σ ^ (cycLen σ x * (k / cycLen σ x)) := by
      rw [← pow_add, ← pow_add, Nat.add_comm]
    rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, this]
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_cycLen, ih]

lemma cycLen_apply (σ : Perm (Fin n)) (x : Fin n) : cycLen σ (σ x) = cycLen σ x := by
  have hcomm : ∀ k : ℕ, (σ ^ k) (σ x) = σ ((σ ^ k) x) := fun k => by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  have h1 : cycLen σ (σ x) ≤ cycLen σ x :=
    Nat.find_min' (exists_pos_pow_eq σ (σ x)) ⟨cycLen_pos σ x, by rw [hcomm, pow_cycLen]⟩
  have h2 : cycLen σ x ≤ cycLen σ (σ x) :=
    Nat.find_min' (exists_pos_pow_eq σ x) ⟨cycLen_pos σ (σ x), by
      apply σ.injective; rw [← hcomm, pow_cycLen]⟩
  omega

lemma cycLen_pow (σ : Perm (Fin n)) (x : Fin n) (k : ℕ) : cycLen σ ((σ ^ k) x) = cycLen σ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, cycLen_apply, ih]

lemma cycLen_symm_apply (σ : Perm (Fin n)) (x : Fin n) : cycLen σ (σ⁻¹ x) = cycLen σ x := by
  have h := cycLen_apply σ (σ⁻¹ x); simpa using h.symm

lemma cycLen_eq_one_iff (σ : Perm (Fin n)) (x : Fin n) : cycLen σ x = 1 ↔ σ x = x := by
  constructor
  · intro h; have := pow_cycLen σ x; rwa [h, pow_one] at this
  · intro h
    have hle : cycLen σ x ≤ 1 := Nat.find_min' (exists_pos_pow_eq σ x) ⟨Nat.one_pos, by simpa using h⟩
    have hpos := cycLen_pos σ x
    omega

/-- Orbit finset of `x` under `σ`. -/
def cycOrb (σ : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range (cycLen σ x)).image (fun k => (σ ^ k) x)

lemma mem_cycOrb_self (σ : Perm (Fin n)) (x : Fin n) : x ∈ cycOrb σ x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (cycLen_pos σ x), by simp⟩

lemma mem_cycOrb_iff {σ : Perm (Fin n)} {x y : Fin n} :
    y ∈ cycOrb σ x ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  constructor
  · intro h; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k % cycLen σ x,
      Finset.mem_range.mpr (Nat.mod_lt _ (cycLen_pos σ x)), (pow_mod_cycLen σ x k).symm⟩

lemma cycOrb_eq_of_mem {σ : Perm (Fin n)} {x y : Fin n} (h : y ∈ cycOrb σ x) :
    cycOrb σ y = cycOrb σ x := by
  obtain ⟨k, rfl⟩ := mem_cycOrb_iff.mp h
  ext z
  simp only [mem_cycOrb_iff]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨m, rfl⟩
    let L := cycLen σ x
    have hL : 0 < L := cycLen_pos σ x
    let r := (m + L - k % L) % L
    refine ⟨r, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, pow_mod_cycLen σ x (r + k), pow_mod_cycLen σ x m]
    congr 2
    have hk : k % L < L := Nat.mod_lt k hL
    dsimp only [r]
    rw [Nat.mod_add_mod]
    have h1 : m + L - k % L + k = m + (L - k % L + k) := by omega
    rw [h1]
    have h2 : (L - k % L + k) % L = 0 := by
      have hdiv := Nat.div_add_mod k L
      have h3 : L - k % L + k = L * (k / L + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h3, Nat.mul_mod_right]
    rw [Nat.add_mod, h2, add_zero, Nat.mod_mod]

/-- Canonical minimum element in the orbit of `x` under `σ`. -/
def orbMin (σ : Perm (Fin n)) (x : Fin n) : Fin n :=
  (cycOrb σ x).min' ⟨x, mem_cycOrb_self σ x⟩

lemma orbMin_eq_of_mem {σ : Perm (Fin n)} {x y : Fin n} (h : y ∈ cycOrb σ x) :
    orbMin σ y = orbMin σ x := by simp only [orbMin, cycOrb_eq_of_mem h]

lemma orbMin_apply (σ : Perm (Fin n)) (x : Fin n) : orbMin σ (σ x) = orbMin σ x :=
  orbMin_eq_of_mem (mem_cycOrb_iff.mpr ⟨1, by simp⟩)

lemma orbMin_mem_cycOrb (σ : Perm (Fin n)) (x : Fin n) : orbMin σ x ∈ cycOrb σ x :=
  Finset.min'_mem _ _

lemma mem_cycOrb_orbMin (σ : Perm (Fin n)) (x : Fin n) : x ∈ cycOrb σ (orbMin σ x) := by
  rw [cycOrb_eq_of_mem (orbMin_mem_cycOrb σ x)]; exact mem_cycOrb_self σ x

lemma exists_pos_in_orb (σ : Perm (Fin n)) (x : Fin n) :
    ∃ k < cycLen σ (orbMin σ x), (σ ^ k) (orbMin σ x) = x := by
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp (mem_cycOrb_orbMin σ x)
  exact ⟨k, Finset.mem_range.mp hk, hkx⟩

/-- Position of `x` in its orbit starting at `orbMin σ x`. -/
def posInOrb (σ : Perm (Fin n)) (x : Fin n) : ℕ :=
  Nat.find (exists_pos_in_orb σ x)

lemma posInOrb_lt (σ : Perm (Fin n)) (x : Fin n) : posInOrb σ x < cycLen σ x := by
  have h : posInOrb σ x < cycLen σ (orbMin σ x) := (Nat.find_spec (exists_pos_in_orb σ x)).1
  have hlen : cycLen σ (orbMin σ x) = cycLen σ x := by
    obtain ⟨k, hk⟩ := mem_cycOrb_iff.mp (orbMin_mem_cycOrb σ x)
    rw [← hk, cycLen_pow]
  exact lt_of_lt_of_eq h hlen

lemma pow_posInOrb (σ : Perm (Fin n)) (x : Fin n) : (σ ^ posInOrb σ x) (orbMin σ x) = x :=
  (Nat.find_spec (exists_pos_in_orb σ x)).2

lemma posInOrb_eq_of_pow {σ : Perm (Fin n)} {x : Fin n} {k : ℕ}
    (hk : k < cycLen σ x) (heq : (σ ^ k) (orbMin σ x) = x) : posInOrb σ x = k := by
  have hlen : cycLen σ (orbMin σ x) = cycLen σ x := by
    obtain ⟨m, hm⟩ := mem_cycOrb_iff.mp (orbMin_mem_cycOrb σ x)
    rw [← hm, cycLen_pow]
  exact pow_inj_lt_cycLen (by rw [hlen]; exact posInOrb_lt σ x) (by rw [hlen]; exact hk)
    ((pow_posInOrb σ x).trans heq.symm)

lemma posInOrb_apply (σ : Perm (Fin n)) (x : Fin n) :
    posInOrb σ (σ x) = (posInOrb σ x + 1) % cycLen σ x := by
  apply posInOrb_eq_of_pow
  · rw [cycLen_apply]; exact Nat.mod_lt _ (cycLen_pos σ x)
  · rw [orbMin_apply]
    have hlen : cycLen σ (orbMin σ x) = cycLen σ x := by
      obtain ⟨m, hm⟩ := mem_cycOrb_iff.mp (orbMin_mem_cycOrb σ x)
      rw [← hm, cycLen_pow]
    rw [← hlen, ← pow_mod_cycLen, pow_succ', Equiv.Perm.mul_apply, pow_posInOrb]

/-- Fixed-point-free involution supported exactly on `S`. -/
def IsMatch (S : Finset (Fin n)) (mp : Perm (Fin n)) : Prop :=
  (∀ x, mp (mp x) = x) ∧ (∀ x ∈ S, mp x ≠ x) ∧ (∀ x ∉ S, mp x = x)

lemma IsMatch.mem_iff {S : Finset (Fin n)} {mp : Perm (Fin n)} (h : IsMatch S mp) (x : Fin n) :
    mp x ∈ S ↔ x ∈ S := by
  constructor
  · intro hpx; by_contra hx; rw [h.2.2 x hx] at hpx; exact hx hpx
  · intro hx; by_contra hpx; have h1 := h.2.2 (mp x) hpx; rw [h.1 x] at h1; exact h.2.1 x hx h1.symm

lemma IsMatch.symm_eq {S : Finset (Fin n)} {mp : Perm (Fin n)} (h : IsMatch S mp) :
    mp⁻¹ = mp :=
  Equiv.ext fun x => mp.injective (by simp [h.1 x])

/-- Matching weight `∏_{x ∈ S} √(V x (mp x))`. -/
def matchWeight (V : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (mp : Perm (Fin n)) : ℝ :=
  ∏ x ∈ S, √(V x (mp x))

/-- Total matching sum on `S`. -/
def matchSum (V : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ mp : Perm (Fin n) with IsMatch S mp, matchWeight V S mp

lemma matchWeight_nonneg (V : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (mp : Perm (Fin n)) :
    0 ≤ matchWeight V S mp :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

lemma matchSum_nonneg (V : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    0 ≤ matchSum V S :=
  Finset.sum_nonneg fun _ _ => matchWeight_nonneg V S _

/-- Collection of disjoint directed odd cycles of length ≥ 3 with exact support `U`. -/
def IsOddCore (U : Finset (Fin n)) (C : Perm (Fin n)) : Prop :=
  (∀ x ∉ U, C x = x) ∧ (∀ x ∈ U, 3 ≤ cycLen C x ∧ Odd (cycLen C x))

/-- Weight of an odd-cycle core `C` on `U`. -/
def coreWeight (V : Matrix (Fin n) (Fin n) ℝ) (U : Finset (Fin n)) (C : Perm (Fin n)) : ℝ :=
  ∏ x ∈ U, V x (C x)

lemma coreWeight_nonneg {V : Matrix (Fin n) (Fin n) ℝ} (hV : ∀ a c, 0 ≤ V a c)
    (U : Finset (Fin n)) (C : Perm (Fin n)) : 0 ≤ coreWeight V U C :=
  Finset.prod_nonneg fun _ _ => hV _ _

/-- Permutation supported on `S` whose cycles on `S` all have even length ≥ 2. -/
def IsEvenOn (S : Finset (Fin n)) (τ : Perm (Fin n)) : Prop :=
  (∀ x ∉ S, τ x = x) ∧ (∀ x ∈ S, τ x ≠ x ∧ Even (cycLen τ x))

private lemma even_odd_disjoint {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) (x₀ : Fin n) (hx₀ : x₀ ∈ S) :
    ∀ k m : ℕ, π₁ (((π₂ * π₁) ^ k) x₀) ≠ ((π₂ * π₁) ^ m) x₀ := by
  intro k m heq
  let ρ := π₂ * π₁
  have hact : ∀ d : ℕ, ∀ y ∈ S, π₁ ((ρ ^ d) y) ≠ y := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro y hy hfix
      match d with
      | 0 => exact h1.2.1 y hy (by simpa using hfix)
      | 1 =>
        have : π₂ (π₁ y) = π₁ y := by
          have := congrArg π₁ hfix; simpa [ρ, h1.1] using this
        exact h2.2.1 (π₁ y) ((h1.mem_iff y).mpr hy) this
      | d + 2 =>
        have hy' : ρ y ∈ S := (h2.mem_iff _).mpr ((h1.mem_iff _).mpr hy)
        have hstep : π₁ ((ρ ^ d) (ρ y)) = ρ y := by
          have h1' : (ρ ^ (d + 2)) y = ρ ((ρ ^ d) (ρ y)) := by
            rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
          rw [h1'] at hfix
          have h3' := congrArg (fun z => π₂ (π₁ z)) hfix
          simp only [ρ, Equiv.Perm.mul_apply, h1.1, h2.1] at h3'
          exact h3'
        exact ih d (by omega) (ρ y) hy' hstep
  have hyS : ∀ r : ℕ, (ρ ^ r) x₀ ∈ S := fun r => by
    induction r with
    | zero => simpa using hx₀
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (h2.mem_iff _).mpr ((h1.mem_iff _).mpr ih)
  rcases le_total m k with hmk | hkm
  · have hstep : π₁ ((ρ ^ (k - m)) ((ρ ^ m) x₀)) = (ρ ^ m) x₀ := by
      have hpow : (ρ ^ (k - m)) ((ρ ^ m) x₀) = (ρ ^ k) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmk]
      rw [hpow]; exact heq
    exact hact (k - m) ((ρ ^ m) x₀) (hyS m) hstep
  · have hstep : π₁ ((ρ ^ (m - k)) ((ρ ^ k) x₀)) = (ρ ^ k) x₀ := by
      have h1' : (ρ ^ m) x₀ = (ρ ^ (m - k)) ((ρ ^ k) x₀) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkm]
      rw [h1'] at heq
      have h2' := congrArg π₁ heq
      rw [h1.1] at h2'
      exact h2'.symm
    exact hact (m - k) ((ρ ^ k) x₀) (hyS k) hstep

private def dihOrb (π₁ π₂ : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  cycOrb (π₂ * π₁) x ∪ (cycOrb (π₂ * π₁) x).image π₁

private lemma mem_dihOrb_iff (π₁ π₂ : Perm (Fin n)) {x y : Fin n} :
    y ∈ dihOrb π₁ π₂ x ↔
      (∃ k : ℕ, ((π₂ * π₁) ^ k) x = y) ∨ (∃ k : ℕ, π₁ (((π₂ * π₁) ^ k) x) = y) := by
  simp only [dihOrb, Finset.mem_union, Finset.mem_image, mem_cycOrb_iff]
  constructor
  · rintro (h | ⟨z, ⟨k, rfl⟩, rfl⟩); exact Or.inl h; exact Or.inr ⟨k, rfl⟩
  · rintro (h | ⟨k, rfl⟩); exact Or.inl h; exact Or.inr ⟨((π₂ * π₁) ^ k) x, ⟨k, rfl⟩, rfl⟩

private lemma dihOrb_self (π₁ π₂ : Perm (Fin n)) (x : Fin n) : x ∈ dihOrb π₁ π₂ x :=
  (mem_dihOrb_iff π₁ π₂).mpr (Or.inl ⟨0, rfl⟩)

private lemma dihOrb_closed_1 {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) {x y : Fin n} (hy : y ∈ dihOrb π₁ π₂ x) :
    π₁ y ∈ dihOrb π₁ π₂ x := by
  rw [mem_dihOrb_iff] at hy ⊢
  rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩
  · exact Or.inl ⟨k, by rw [h1.1]⟩

private lemma dihOrb_closed_2 {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) {x y : Fin n} (hy : y ∈ dihOrb π₁ π₂ x) :
    π₂ y ∈ dihOrb π₁ π₂ x := by
  rw [mem_dihOrb_iff] at hy ⊢
  rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · let ρ := π₂ * π₁
    let L := cycLen ρ x
    have hL := cycLen_pos ρ x
    have hstep : π₁ (π₂ ((ρ ^ k) x)) = (ρ ^ (k + L - 1)) x := by
      have hρ_inv : ρ⁻¹ = π₁ * π₂ := by
        change (π₂ * π₁)⁻¹ = π₁ * π₂; rw [_root_.mul_inv_rev, h1.symm_eq, h2.symm_eq]
      have h1' : π₁ (π₂ ((ρ ^ k) x)) = ρ⁻¹ ((ρ ^ k) x) := by rw [hρ_inv]; rfl
      rw [h1']
      apply ρ.injective
      rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ']
      have h2' : k + L - 1 + 1 = k + L := by omega
      rw [h2', pow_add, Equiv.Perm.mul_apply, pow_cycLen]
    exact Or.inr ⟨k + L - 1, by rw [← hstep, h1.1]⟩
  · exact Or.inl ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]; rfl⟩

private lemma dihOrb_eq_of_mem {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) {x y : Fin n} (hy : y ∈ dihOrb π₁ π₂ x) :
    dihOrb π₁ π₂ y = dihOrb π₁ π₂ x := by
  have hsub : ∀ {a b}, b ∈ dihOrb π₁ π₂ a → dihOrb π₁ π₂ b ⊆ dihOrb π₁ π₂ a := by
    intro a b hb z hz
    have hpow : ∀ k : ℕ, ((π₂ * π₁) ^ k) b ∈ dihOrb π₁ π₂ a := fun k => by
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact dihOrb_closed_2 h1 h2 (dihOrb_closed_1 h1 ih)
    rcases (mem_dihOrb_iff π₁ π₂).mp hz with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hpow k
    · exact dihOrb_closed_1 h1 (hpow k)
  have hsym : x ∈ dihOrb π₁ π₂ y := by
    rcases (mem_dihOrb_iff π₁ π₂).mp hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Finset.mem_union_left _ (by
        rw [cycOrb_eq_of_mem (mem_cycOrb_iff.mpr ⟨k, rfl⟩)]; exact mem_cycOrb_self _ _)
    · have h1' : ((π₂ * π₁) ^ k) x ∈ dihOrb π₁ π₂ (π₁ (((π₂ * π₁) ^ k) x)) := by
        have := dihOrb_closed_1 h1 (dihOrb_self π₁ π₂ (π₁ (((π₂ * π₁) ^ k) x)))
        rwa [h1.1] at this
      have h2' : x ∈ dihOrb π₁ π₂ (((π₂ * π₁) ^ k) x) :=
        Finset.mem_union_left _ (by
          rw [cycOrb_eq_of_mem (mem_cycOrb_iff.mpr ⟨k, rfl⟩)]; exact mem_cycOrb_self _ _)
      exact hsub h1' h2'
  exact Finset.Subset.antisymm (hsub hy) (hsub hsym)

private lemma dihOrb_subset {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) {x : Fin n} (hx : x ∈ S) :
    dihOrb π₁ π₂ x ⊆ S := by
  intro y hy
  have hpow : ∀ k : ℕ, ((π₂ * π₁) ^ k) x ∈ S := fun k => by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (h2.mem_iff _).mpr ((h1.mem_iff _).mpr ih)
  rcases (mem_dihOrb_iff π₁ π₂).mp hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact hpow k
  · exact (h1.mem_iff _).mpr (hpow k)

private def pairToEven (S : Finset (Fin n)) (π₁ π₂ : Perm (Fin n)) : Fin n → Fin n :=
  fun x =>
    if x ∈ S then
      let x₀ := (dihOrb π₁ π₂ x).min' ⟨x, dihOrb_self π₁ π₂ x⟩
      if x ∈ cycOrb (π₂ * π₁) x₀ then π₁ x else π₂ x
    else x

private lemma pairToEven_isPerm {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) :
    Function.Bijective (pairToEven S π₁ π₂) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [pairToEven, hx, hy, ite_true] at hxy
    set x₀ := (dihOrb π₁ π₂ x).min' ⟨x, dihOrb_self π₁ π₂ x⟩
    set y₀ := (dihOrb π₁ π₂ y).min' ⟨y, dihOrb_self π₁ π₂ y⟩
    have hx₀_mem : x₀ ∈ dihOrb π₁ π₂ x := Finset.min'_mem _ _
    have hx₀S : x₀ ∈ S := dihOrb_subset h1 h2 hx hx₀_mem
    have hstepx : pairToEven S π₁ π₂ x ∈ dihOrb π₁ π₂ x := by
      simp only [pairToEven, hx, ite_true]
      split_ifs
      · exact dihOrb_closed_1 h1 (dihOrb_self π₁ π₂ x)
      · exact dihOrb_closed_2 h1 h2 (dihOrb_self π₁ π₂ x)
    have hstepy : pairToEven S π₁ π₂ y ∈ dihOrb π₁ π₂ y := by
      simp only [pairToEven, hy, ite_true]
      split_ifs
      · exact dihOrb_closed_1 h1 (dihOrb_self π₁ π₂ y)
      · exact dihOrb_closed_2 h1 h2 (dihOrb_self π₁ π₂ y)
    have hsame_orb : dihOrb π₁ π₂ x = dihOrb π₁ π₂ y := by
      have h1' := dihOrb_eq_of_mem h1 h2 hstepx
      have h2' := dihOrb_eq_of_mem h1 h2 hstepy
      have heq_f : pairToEven S π₁ π₂ x = pairToEven S π₁ π₂ y := by
        simp only [pairToEven, hx, hy, ite_true]; exact hxy
      rw [heq_f] at h1'
      exact h1'.symm.trans h2'
    have hmin_eq : x₀ = y₀ := by simp only [x₀, y₀, hsame_orb]
    rw [← hmin_eq] at hxy
    split_ifs at hxy with hcx hcy hcy
    · exact π₁.injective hxy
    · have hy_dih : y ∈ dihOrb π₁ π₂ x₀ := by
        rw [dihOrb_eq_of_mem h1 h2 hx₀_mem, hsame_orb]; exact dihOrb_self π₁ π₂ y
      rcases (mem_dihOrb_iff π₁ π₂).mp hy_dih with hcyc | ⟨m, hm⟩
      · exact absurd (mem_cycOrb_iff.mpr hcyc) hcy
      · obtain ⟨k, hk⟩ := mem_cycOrb_iff.mp hcx
        have hbad : π₁ (((π₂ * π₁) ^ k) x₀) = ((π₂ * π₁) ^ (m + 1)) x₀ := by
          rw [hk, pow_succ', Equiv.Perm.mul_apply]
          change π₁ x = π₂ (π₁ (((π₂ * π₁) ^ m) x₀))
          rw [hm]; exact hxy
        exact absurd hbad (even_odd_disjoint h1 h2 x₀ hx₀S k (m + 1))
    · have hx_dih : x ∈ dihOrb π₁ π₂ x₀ := by
        rw [dihOrb_eq_of_mem h1 h2 hx₀_mem]; exact dihOrb_self π₁ π₂ x
      rcases (mem_dihOrb_iff π₁ π₂).mp hx_dih with hcyc | ⟨m, hm⟩
      · exact absurd (mem_cycOrb_iff.mpr hcyc) hcx
      · obtain ⟨k, hk⟩ := mem_cycOrb_iff.mp hcy
        have hbad : π₁ (((π₂ * π₁) ^ k) x₀) = ((π₂ * π₁) ^ (m + 1)) x₀ := by
          rw [hk, pow_succ', Equiv.Perm.mul_apply]
          change π₁ y = π₂ (π₁ (((π₂ * π₁) ^ m) x₀))
          rw [hm]; exact hxy.symm
        exact absurd hbad (even_odd_disjoint h1 h2 x₀ hx₀S k (m + 1))
    · exact π₂.injective hxy
  · simp only [pairToEven, hx, hy, ite_true, ite_false] at hxy
    have hmem : pairToEven S π₁ π₂ x ∈ S := by
      simp only [pairToEven, hx, ite_true]
      split_ifs
      · exact (h1.mem_iff x).mpr hx
      · exact (h2.mem_iff x).mpr hx
    simp only [pairToEven, hx, ite_true] at hmem
    rw [hxy] at hmem; exact absurd hmem hy
  · simp only [pairToEven, hx, hy, ite_true, ite_false] at hxy
    have hmem : pairToEven S π₁ π₂ y ∈ S := by
      simp only [pairToEven, hy, ite_true]
      split_ifs
      · exact (h1.mem_iff y).mpr hy
      · exact (h2.mem_iff y).mpr hy
    simp only [pairToEven, hy, ite_true] at hmem
    rw [← hxy] at hmem; exact absurd hmem hx
  · simp only [pairToEven, hx, hy, ite_false] at hxy; exact hxy

private def pairToPerm {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) : Perm (Fin n) :=
  Equiv.ofBijective (pairToEven S π₁ π₂) (pairToEven_isPerm h1 h2)

private lemma pairToPerm_apply_of_not_mem {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) {x : Fin n} (hx : x ∉ S) :
    pairToPerm h1 h2 x = x := by
  change pairToEven S π₁ π₂ x = x; simp [pairToEven, hx]

private lemma pairToPerm_pow_from_min {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) {x₀ : Fin n} (hx₀S : x₀ ∈ S)
    (hmin : (dihOrb π₁ π₂ x₀).min' ⟨x₀, dihOrb_self π₁ π₂ x₀⟩ = x₀) :
    ∀ k : ℕ,
      ((pairToPerm h1 h2) ^ (2 * k)) x₀ = ((π₂ * π₁) ^ k) x₀ ∧
      ((pairToPerm h1 h2) ^ (2 * k + 1)) x₀ = π₁ (((π₂ * π₁) ^ k) x₀) := by
  have hmin_of : ∀ y ∈ dihOrb π₁ π₂ x₀,
      (dihOrb π₁ π₂ y).min' ⟨y, dihOrb_self π₁ π₂ y⟩ = x₀ := fun y hy => by
    simp only [dihOrb_eq_of_mem h1 h2 hy, hmin]
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    change pairToEven S π₁ π₂ x₀ = π₁ x₀
    simp only [pairToEven, hx₀S, ite_true, hmin, mem_cycOrb_self, ite_true]
  | succ k ih =>
    have hodd_mem : π₁ (((π₂ * π₁) ^ k) x₀) ∈ dihOrb π₁ π₂ x₀ :=
      (mem_dihOrb_iff π₁ π₂).mpr (Or.inr ⟨k, rfl⟩)
    have hodd_S : π₁ (((π₂ * π₁) ^ k) x₀) ∈ S := dihOrb_subset h1 h2 hx₀S hodd_mem
    have hodd_not_cyc : π₁ (((π₂ * π₁) ^ k) x₀) ∉ cycOrb (π₂ * π₁) x₀ := by
      intro hc; obtain ⟨m, hm⟩ := mem_cycOrb_iff.mp hc
      exact even_odd_disjoint h1 h2 x₀ hx₀S k m hm.symm
    have hstep1 : pairToPerm h1 h2 (π₁ (((π₂ * π₁) ^ k) x₀)) = ((π₂ * π₁) ^ (k + 1)) x₀ := by
      change pairToEven S π₁ π₂ (π₁ (((π₂ * π₁) ^ k) x₀)) = _
      simp only [pairToEven, hodd_S, ite_true, hmin_of _ hodd_mem, hodd_not_cyc, ite_false]
      rw [pow_succ', Equiv.Perm.mul_apply]; rfl
    have hev1 : (pairToPerm h1 h2 ^ (2 * (k + 1))) x₀ = ((π₂ * π₁) ^ (k + 1)) x₀ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        ih.2, hstep1]
    have hev1_mem : ((π₂ * π₁) ^ (k + 1)) x₀ ∈ dihOrb π₁ π₂ x₀ :=
      (mem_dihOrb_iff π₁ π₂).mpr (Or.inl ⟨k + 1, rfl⟩)
    have hev1_S : ((π₂ * π₁) ^ (k + 1)) x₀ ∈ S := dihOrb_subset h1 h2 hx₀S hev1_mem
    have hev1_cyc : ((π₂ * π₁) ^ (k + 1)) x₀ ∈ cycOrb (π₂ * π₁) x₀ := mem_cycOrb_iff.mpr ⟨k + 1, rfl⟩
    have hstep2 : pairToPerm h1 h2 (((π₂ * π₁) ^ (k + 1)) x₀) = π₁ (((π₂ * π₁) ^ (k + 1)) x₀) := by
      change pairToEven S π₁ π₂ (((π₂ * π₁) ^ (k + 1)) x₀) = _
      simp only [pairToEven, hev1_S, ite_true, hmin_of _ hev1_mem, hev1_cyc, ite_true]
    exact ⟨hev1, by rw [pow_succ', Equiv.Perm.mul_apply, hev1, hstep2]⟩

private lemma pairToPerm_cycLen {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) {x₀ : Fin n} (hx₀S : x₀ ∈ S)
    (hmin : (dihOrb π₁ π₂ x₀).min' ⟨x₀, dihOrb_self π₁ π₂ x₀⟩ = x₀) :
    cycLen (pairToPerm h1 h2) x₀ = 2 * cycLen (π₂ * π₁) x₀ := by
  have hpow := pairToPerm_pow_from_min h1 h2 hx₀S hmin
  have hle : cycLen (pairToPerm h1 h2) x₀ ≤ 2 * cycLen (π₂ * π₁) x₀ :=
    Nat.find_min' (exists_pos_pow_eq (pairToPerm h1 h2) x₀)
      ⟨by have := cycLen_pos (π₂ * π₁) x₀; omega, by rw [(hpow _).1, pow_cycLen]⟩
  have hge : 2 * cycLen (π₂ * π₁) x₀ ≤ cycLen (pairToPerm h1 h2) x₀ := by
    by_contra hlt; push Not at hlt
    have hpos := cycLen_pos (pairToPerm h1 h2) x₀
    have hfix := pow_cycLen (pairToPerm h1 h2) x₀
    rcases Nat.even_or_odd (cycLen (pairToPerm h1 h2) x₀) with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show cycLen (pairToPerm h1 h2) x₀ = 2 * r by omega, (hpow r).1] at hfix
      exact pow_ne_of_lt_cycLen (show 0 < r by omega) (show r < cycLen (π₂ * π₁) x₀ by omega) hfix
    · rw [hr, (hpow r).2] at hfix
      exact even_odd_disjoint h1 h2 x₀ hx₀S r 0 hfix
  omega

private lemma pairToPerm_isEvenOn {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) :
    IsEvenOn S (pairToPerm h1 h2) := by
  refine ⟨fun x hx => pairToPerm_apply_of_not_mem h1 h2 hx, fun x hx => ?_⟩
  set x₀ := (dihOrb π₁ π₂ x).min' ⟨x, dihOrb_self π₁ π₂ x⟩
  have hx₀_dih : x₀ ∈ dihOrb π₁ π₂ x := Finset.min'_mem _ _
  have hx₀S : x₀ ∈ S := dihOrb_subset h1 h2 hx hx₀_dih
  have hmin : (dihOrb π₁ π₂ x₀).min' ⟨x₀, dihOrb_self π₁ π₂ x₀⟩ = x₀ := by
    simp only [dihOrb_eq_of_mem h1 h2 hx₀_dih, x₀]
  have hpow := pairToPerm_pow_from_min h1 h2 hx₀S hmin
  have hL := pairToPerm_cycLen h1 h2 hx₀S hmin
  have hx_in_orb : x ∈ cycOrb (pairToPerm h1 h2) x₀ := by
    have hx_dih : x ∈ dihOrb π₁ π₂ x₀ := by
      rw [dihOrb_eq_of_mem h1 h2 hx₀_dih]; exact dihOrb_self π₁ π₂ x
    rcases (mem_dihOrb_iff π₁ π₂).mp hx_dih with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact mem_cycOrb_iff.mpr ⟨2 * k, by rw [(hpow k).1, hk]⟩
    · exact mem_cycOrb_iff.mpr ⟨2 * k + 1, by rw [(hpow k).2, hk]⟩
  have hlen_x : cycLen (pairToPerm h1 h2) x = 2 * cycLen (π₂ * π₁) x₀ := by
    obtain ⟨k, hk⟩ := mem_cycOrb_iff.mp hx_in_orb
    rw [← hk, cycLen_pow, hL]
  refine ⟨?_, ⟨cycLen (π₂ * π₁) x₀, by rw [hlen_x]; omega⟩⟩
  intro hfix
  have h1' := (cycLen_eq_one_iff (pairToPerm h1 h2) x).mpr hfix
  have hpos := cycLen_pos (π₂ * π₁) x₀
  omega

private lemma pairToPerm_recover {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) :
    let τ := pairToPerm h1 h2
    (∀ x ∈ S, π₁ x = if Even (posInOrb τ x) then τ x else τ⁻¹ x) ∧
    (∀ x ∈ S, π₂ x = if Odd (posInOrb τ x) then τ x else τ⁻¹ x) := by
  have hrec : ∀ x ∈ S,
      (π₁ x = if Even (posInOrb (pairToPerm h1 h2) x) then pairToPerm h1 h2 x else (pairToPerm h1 h2)⁻¹ x) ∧
      (π₂ x = if Odd (posInOrb (pairToPerm h1 h2) x) then pairToPerm h1 h2 x else (pairToPerm h1 h2)⁻¹ x) := by
    intro x hx
    set x₀ := (dihOrb π₁ π₂ x).min' ⟨x, dihOrb_self π₁ π₂ x⟩
    have hx₀_dih : x₀ ∈ dihOrb π₁ π₂ x := Finset.min'_mem _ _
    have hx₀S : x₀ ∈ S := dihOrb_subset h1 h2 hx hx₀_dih
    have hmin : (dihOrb π₁ π₂ x₀).min' ⟨x₀, dihOrb_self π₁ π₂ x₀⟩ = x₀ := by
      simp only [dihOrb_eq_of_mem h1 h2 hx₀_dih, x₀]
    have hpow := pairToPerm_pow_from_min h1 h2 hx₀S hmin
    have horb_eq : cycOrb (pairToPerm h1 h2) x₀ = dihOrb π₁ π₂ x₀ := by
      ext y
      constructor
      · intro hy
        obtain ⟨m, rfl⟩ := mem_cycOrb_iff.mp hy
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [show m = 2 * k by omega, (hpow k).1]
          exact (mem_dihOrb_iff π₁ π₂).mpr (Or.inl ⟨k, rfl⟩)
        · rw [hk, (hpow k).2]
          exact (mem_dihOrb_iff π₁ π₂).mpr (Or.inr ⟨k, rfl⟩)
      · intro hy
        rcases (mem_dihOrb_iff π₁ π₂).mp hy with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact mem_cycOrb_iff.mpr ⟨2 * k, by rw [(hpow k).1, hk]⟩
        · exact mem_cycOrb_iff.mpr ⟨2 * k + 1, by rw [(hpow k).2, hk]⟩
    have hx_in : x ∈ cycOrb (pairToPerm h1 h2) x₀ := by
      rw [horb_eq, dihOrb_eq_of_mem h1 h2 hx₀_dih]; exact dihOrb_self π₁ π₂ x
    have horb_min_x : orbMin (pairToPerm h1 h2) x = x₀ := by
      simp only [orbMin, cycOrb_eq_of_mem hx_in, horb_eq, hmin]
    have hx_eq : (pairToPerm h1 h2 ^ posInOrb (pairToPerm h1 h2) x) x₀ = x := by
      rw [← horb_min_x]; exact pow_posInOrb (pairToPerm h1 h2) x
    rcases Nat.even_or_odd (posInOrb (pairToPerm h1 h2) x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : posInOrb (pairToPerm h1 h2) x = 2 * k := by omega
      have heven : Even (posInOrb (pairToPerm h1 h2) x) := ⟨k, hk⟩
      have hnotodd : ¬ Odd (posInOrb (pairToPerm h1 h2) x) := Nat.not_odd_iff_even.mpr heven
      rw [ite_eq_left heven, ite_eq_right hnotodd]
      have hx_val : x = ((π₂ * π₁) ^ k) x₀ := by rw [← hx_eq, hk2, (hpow k).1]
      have hτx : pairToPerm h1 h2 x = π₁ x := by
        rw [hx_val, ← (hpow k).1, ← Equiv.Perm.mul_apply, ← pow_succ', (hpow k).2, (hpow k).1]
      have hτix : (pairToPerm h1 h2)⁻¹ x = π₂ x := by
        apply (pairToPerm h1 h2).injective
        rw [perm_apply_inv]
        let Lρ := cycLen (π₂ * π₁) x₀
        have hLρ := cycLen_pos (π₂ * π₁) x₀
        let r := (k + Lρ - 1) % Lρ
        have hr_next : (r + 1) % Lρ = k % Lρ := by
          dsimp only [r]; rw [Nat.mod_add_mod]
          have : k + Lρ - 1 + 1 = k + Lρ := by omega
          rw [this, Nat.add_mod_right]
        have hρ_step : ((π₂ * π₁) ^ (r + 1)) x₀ = ((π₂ * π₁) ^ k) x₀ := by
          rw [pow_mod_cycLen (π₂ * π₁) x₀ (r + 1), hr_next, ← pow_mod_cycLen]
        have hπ2_eq : π₂ (((π₂ * π₁) ^ k) x₀) = π₁ (((π₂ * π₁) ^ r) x₀) := by
          rw [← hρ_step, pow_succ', Equiv.Perm.mul_apply]
          change π₂ (π₂ (π₁ (((π₂ * π₁) ^ r) x₀))) = _
          rw [h2.1]
        rw [hx_val, hπ2_eq, ← (hpow r).2, ← Equiv.Perm.mul_apply, ← pow_succ',
          show 2 * r + 1 + 1 = 2 * (r + 1) by omega, (hpow (r + 1)).1, hρ_step]
      exact ⟨hτx.symm, hτix.symm⟩
    · have hodd : Odd (posInOrb (pairToPerm h1 h2) x) := ⟨k, hk⟩
      have hnoteven : ¬ Even (posInOrb (pairToPerm h1 h2) x) := Nat.not_even_iff_odd.mpr hodd
      rw [ite_eq_right hnoteven, ite_eq_left hodd]
      have hx_val : x = π₁ (((π₂ * π₁) ^ k) x₀) := by rw [← hx_eq, hk, (hpow k).2]
      have hτix : (pairToPerm h1 h2)⁻¹ x = π₁ x := by
        apply (pairToPerm h1 h2).injective
        rw [perm_apply_inv, hx_val, h1.1]
        conv_rhs => rw [← (hpow k).1, ← Equiv.Perm.mul_apply, ← pow_succ', (hpow k).2]
      have hτx : pairToPerm h1 h2 x = π₂ x := by
        have hstep : pairToPerm h1 h2 (π₁ (((π₂ * π₁) ^ k) x₀)) = ((π₂ * π₁) ^ (k + 1)) x₀ := by
          rw [← (hpow k).2, ← Equiv.Perm.mul_apply, ← pow_succ',
            show 2 * k + 1 + 1 = 2 * (k + 1) by omega, (hpow (k + 1)).1]
        rw [hx_val, hstep, pow_succ', Equiv.Perm.mul_apply]; rfl
      exact ⟨hτix.symm, hτx.symm⟩
  exact ⟨fun x hx => (hrec x hx).1, fun x hx => (hrec x hx).2⟩

private lemma pairToPerm_weight {V : Matrix (Fin n) (Fin n) ℝ}
    (hV_sym : V.IsSymm) (hV_nn : ∀ a c, 0 ≤ V a c)
    {S : Finset (Fin n)} {π₁ π₂ : Perm (Fin n)}
    (h1 : IsMatch S π₁) (h2 : IsMatch S π₂) :
    matchWeight V S π₁ * matchWeight V S π₂ = ∏ x ∈ S, V x (pairToPerm h1 h2 x) := by
  let τ := pairToPerm h1 h2
  have hrec := pairToPerm_recover h1 h2
  have hmul : matchWeight V S π₁ * matchWeight V S π₂ =
      ∏ x ∈ S, √(V x (τ x)) * √(V x (τ⁻¹ x)) := by
    unfold matchWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [hrec.1 x hx, hrec.2 x hx]
    by_cases he : Even (posInOrb τ x)
    · have ho : ¬ Odd (posInOrb τ x) := Nat.not_odd_iff_even.mpr he
      rw [ite_eq_left he, ite_eq_right ho]
    · have ho : Odd (posInOrb τ x) := Nat.not_even_iff_odd.mp he
      rw [ite_eq_right he, ite_eq_left ho, mul_comm]
  rw [hmul, Finset.prod_mul_distrib]
  have hinv_prod : ∏ x ∈ S, √(V x (τ⁻¹ x)) = ∏ x ∈ S, √(V x (τ x)) := by
    have hτS : ∀ x ∈ S, τ⁻¹ x ∈ S := fun x hx => by
      by_contra hnot
      have hfix := pairToPerm_apply_of_not_mem h1 h2 hnot
      have h1' : τ⁻¹ x = x := by simpa [τ] using hfix.symm
      rw [← h1'] at hx; exact hnot hx
    have hτS' : ∀ x ∈ S, τ x ∈ S := fun x hx => by
      by_contra hnot
      have hfix := pairToPerm_apply_of_not_mem h1 h2 hnot
      have : x = τ x := τ.injective (by simpa [τ] using hfix.symm)
      rw [this] at hx; exact hnot hx
    refine Finset.prod_bij (fun x _ => τ⁻¹ x) (fun x hx => hτS x hx)
      (fun _ _ _ _ h => τ⁻¹.injective h)
      (fun y hy => ⟨τ y, hτS' y hy, by simp⟩) (fun x _ => ?_)
    rw [perm_apply_inv, hV_sym.apply]
  rw [hinv_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => Real.mul_self_sqrt (hV_nn _ _)

private lemma core_even_mul_props {U S : Finset (Fin n)} (hUS : Disjoint U S)
    {C τ : Perm (Fin n)} (hC : IsOddCore U C) (hτ : IsEvenOn S τ) :
    (∀ x ∈ U, (C * τ) x = C x ∧ cycLen (C * τ) x = cycLen C x) ∧
    (∀ x ∈ S, (C * τ) x = τ x ∧ cycLen (C * τ) x = cycLen τ x) ∧
    (∀ x, x ∉ U → x ∉ S → (C * τ) x = x) := by
  have hC_mem : ∀ x ∈ U, C x ∈ U := fun x hx => by
    by_contra hnot
    have h2 : C x = x := C.injective (hC.1 (C x) hnot)
    have := (cycLen_eq_one_iff C x).mpr h2; have := (hC.2 x hx).1; omega
  have hτ_mem : ∀ x ∈ S, τ x ∈ S := fun x hx => by
    by_contra hnot; exact (hτ.2 x hx).1 (τ.injective (hτ.1 (τ x) hnot))
  have hactU : ∀ x ∈ U, (C * τ) x = C x := fun x hx => by
    simp [Equiv.Perm.mul_apply, hτ.1 x (Finset.disjoint_left.mp hUS hx)]
  have hactS : ∀ x ∈ S, (C * τ) x = τ x := fun x hx => by
    simp [Equiv.Perm.mul_apply, hC.1 _ (Finset.disjoint_right.mp hUS (hτ_mem x hx))]
  have hpowU : ∀ x ∈ U, ∀ k : ℕ, ((C * τ) ^ k) x = (C ^ k) x := fun x hx k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkU : (C ^ k) x ∈ U := by
        clear ih; induction k with
        | zero => simpa using hx
        | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact hC_mem _ ihm
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hactU _ hkU, pow_succ', Equiv.Perm.mul_apply]
  have hpowS : ∀ x ∈ S, ∀ k : ℕ, ((C * τ) ^ k) x = (τ ^ k) x := fun x hx k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkS : (τ ^ k) x ∈ S := by
        clear ih; induction k with
        | zero => simpa using hx
        | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact hτ_mem _ ihm
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hactS _ hkS, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨fun x hx => ⟨hactU x hx, ?_⟩, fun x hx => ⟨hactS x hx, ?_⟩, fun x hxU hxS => ?_⟩
  · have h1 : cycLen (C * τ) x ≤ cycLen C x :=
      Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos C x, by rw [hpowU x hx, pow_cycLen]⟩
    have h2 : cycLen C x ≤ cycLen (C * τ) x :=
      Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos (C * τ) x, by rw [← hpowU x hx, pow_cycLen]⟩
    omega
  · have h1 : cycLen (C * τ) x ≤ cycLen τ x :=
      Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos τ x, by rw [hpowS x hx, pow_cycLen]⟩
    have h2 : cycLen τ x ≤ cycLen (C * τ) x :=
      Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos (C * τ) x, by rw [← hpowS x hx, pow_cycLen]⟩
    omega
  · simp [Equiv.Perm.mul_apply, hτ.1 x hxS, hC.1 x hxU]

private lemma norm_sq_le_perm {V : Matrix (Fin n) (Fin n) ℝ}
    (hV_sym : V.IsSymm) (hV_diag : ∀ k, V k k = 1) (hV_nn : ∀ a c, 0 ≤ V a c) (i : Fin n) :
    ∑ U : Finset (Fin n) with i ∉ U,
      ∑ C : Perm (Fin n) with IsOddCore U C,
        coreWeight V U C * ∑ S ∈ Uᶜ.powerset, (matchSum V (symmDiff S {i})) ^ 2 ≤
      V.permanent := by
  have hcancel : ∀ T : Finset (Fin n), symmDiff (symmDiff T {i}) {i} = T := fun T => by
    ext x; simp
  have hreindex : ∀ U : Finset (Fin n), i ∉ U →
      ∑ S ∈ Uᶜ.powerset, (matchSum V (symmDiff S {i})) ^ 2 =
      ∑ S ∈ Uᶜ.powerset, (matchSum V S) ^ 2 := fun U hiU => by
    have hiUc : i ∈ Uᶜ := Finset.mem_compl.mpr hiU
    refine Finset.sum_bij (fun S _ => symmDiff S {i}) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS; rw [Finset.mem_powerset] at hS ⊢; intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hxS, _⟩ | ⟨hxi, _⟩
      · exact hS hxS
      · rw [Finset.mem_singleton.mp hxi]; exact hiUc
    · intro S₁ _ S₂ _ heq; have := congrArg (fun T => symmDiff T {i}) heq; simpa [hcancel] using this
    · intro S hS
      refine ⟨symmDiff S {i}, ?_, hcancel S⟩
      rw [Finset.mem_powerset] at hS ⊢; intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hxS, _⟩ | ⟨hxi, _⟩
      · exact hS hxS
      · rw [Finset.mem_singleton.mp hxi]; exact hiUc
  let Tup := Finset (Fin n) × Perm (Fin n) × Finset (Fin n) × Perm (Fin n) × Perm (Fin n)
  let T : Finset Tup := Finset.univ.filter fun q =>
    i ∉ q.1 ∧ IsOddCore q.1 q.2.1 ∧ q.2.2.1 ⊆ q.1ᶜ ∧ IsMatch q.2.2.1 q.2.2.2.1 ∧ IsMatch q.2.2.1 q.2.2.2.2
  have hsumT :
      (∑ U : Finset (Fin n) with i ∉ U,
        ∑ C : Perm (Fin n) with IsOddCore U C,
          coreWeight V U C * ∑ S ∈ Uᶜ.powerset, (matchSum V (symmDiff S {i})) ^ 2) =
      ∑ q ∈ T, coreWeight V q.1 q.2.1 * (matchWeight V q.2.2.1 q.2.2.2.1 * matchWeight V q.2.2.1 q.2.2.2.2) := by
    have h1 :
        (∑ U : Finset (Fin n) with i ∉ U,
          ∑ C : Perm (Fin n) with IsOddCore U C,
            coreWeight V U C * ∑ S ∈ Uᶜ.powerset, (matchSum V (symmDiff S {i})) ^ 2) =
        ∑ U : Finset (Fin n) with i ∉ U,
          ∑ C : Perm (Fin n) with IsOddCore U C,
            ∑ S ∈ Uᶜ.powerset,
              ∑ π₁ : Perm (Fin n) with IsMatch S π₁,
                ∑ π₂ : Perm (Fin n) with IsMatch S π₂,
                  coreWeight V U C * (matchWeight V S π₁ * matchWeight V S π₂) := by
      refine Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun C _ => ?_
      rw [hreindex U (Finset.mem_filter.mp hU).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [sq, matchSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1]
    simp only [T, Finset.sum_filter]
    symm
    calc ∑ x : Tup,
            (if i ∉ x.1 ∧ IsOddCore x.1 x.2.1 ∧ x.2.2.1 ⊆ x.1ᶜ ∧
                IsMatch x.2.2.1 x.2.2.2.1 ∧ IsMatch x.2.2.1 x.2.2.2.2
             then coreWeight V x.1 x.2.1 * (matchWeight V x.2.2.1 x.2.2.2.1 * matchWeight V x.2.2.1 x.2.2.2.2)
             else 0)
        = ∑ U : Finset (Fin n), ∑ C : Perm (Fin n), ∑ S : Finset (Fin n),
            ∑ π₁ : Perm (Fin n), ∑ π₂ : Perm (Fin n),
              (if i ∉ U ∧ IsOddCore U C ∧ S ⊆ Uᶜ ∧ IsMatch S π₁ ∧ IsMatch S π₂
               then coreWeight V U C * (matchWeight V S π₁ * matchWeight V S π₂) else 0) := by
          simp only [Tup, Fintype.sum_prod_type]
      _ = _ := by
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hU : i ∉ U
          · simp only [hU, not_false_eq_true, true_and, ite_true]
            refine Finset.sum_congr rfl fun C _ => ?_
            by_cases hC : IsOddCore U C
            · simp only [hC, true_and, ite_true]
              rw [sum_powerset_filter]
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : S ⊆ Uᶜ
              · simp only [hS, true_and, ite_true]
                refine Finset.sum_congr rfl fun π₁ _ => ?_
                by_cases h1m : IsMatch S π₁
                · simp only [h1m, true_and, ite_true]
                · simp [h1m]
              · simp [hS]
            · simp [hC]
          · simp [hU]
  rw [hsumT, perm_rows]
  let f : Tup → Perm (Fin n) := fun q =>
    if h : IsMatch q.2.2.1 q.2.2.2.1 ∧ IsMatch q.2.2.1 q.2.2.2.2 then
      q.2.1 * pairToPerm h.1 h.2
    else 1
  have hwt : ∀ q ∈ T,
      coreWeight V q.1 q.2.1 * (matchWeight V q.2.2.1 q.2.2.2.1 * matchWeight V q.2.2.1 q.2.2.2.2) =
        ∏ x : Fin n, V x (f q x) := by
    intro q hq
    obtain ⟨_, hC, hSU, h1, h2⟩ := (Finset.mem_filter.mp hq).2
    have hdisj : Disjoint q.1 q.2.2.1 := disjoint_compl_right.mono_right hSU
    have hf : f q = q.2.1 * pairToPerm h1 h2 := dite_eq_left ⟨h1, h2⟩
    rw [hf, pairToPerm_weight hV_sym hV_nn h1 h2, coreWeight]
    have hprops := core_even_mul_props hdisj hC (pairToPerm_isEvenOn h1 h2)
    have hsplit : ∏ x : Fin n, V x ((q.2.1 * pairToPerm h1 h2) x) =
        (∏ x ∈ q.1 ∪ q.2.2.1, V x ((q.2.1 * pairToPerm h1 h2) x)) *
        (∏ x ∈ (q.1 ∪ q.2.2.1)ᶜ, V x ((q.2.1 * pairToPerm h1 h2) x)) := by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit, Finset.prod_union hdisj]
    have hone : ∏ x ∈ (q.1 ∪ q.2.2.1)ᶜ, V x ((q.2.1 * pairToPerm h1 h2) x) = 1 :=
      Finset.prod_eq_one fun x hx => by
        have hnot := Finset.mem_compl.mp hx; rw [Finset.mem_union, not_or] at hnot
        rw [hprops.2.2 x hnot.1 hnot.2, hV_diag]
    rw [hone, mul_one]
    congr 1
    · exact Finset.prod_congr rfl fun x hx => by rw [(hprops.1 x hx).1]
    · exact Finset.prod_congr rfl fun x hx => by rw [(hprops.2.1 x hx).1]
  have hinj : ∀ q₁ ∈ T, ∀ q₂ ∈ T, f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    obtain ⟨_, hC₁, hSU₁, h1₁, h2₁⟩ := (Finset.mem_filter.mp hq₁).2
    obtain ⟨_, hC₂, hSU₂, h1₂, h2₂⟩ := (Finset.mem_filter.mp hq₂).2
    have hf₁ : f q₁ = q₁.2.1 * pairToPerm h1₁ h2₁ := dite_eq_left ⟨h1₁, h2₁⟩
    have hf₂ : f q₂ = q₂.2.1 * pairToPerm h1₂ h2₂ := dite_eq_left ⟨h1₂, h2₂⟩
    rw [hf₁, hf₂] at hfeq
    have hdisj₁ : Disjoint q₁.1 q₁.2.2.1 := disjoint_compl_right.mono_right hSU₁
    have hdisj₂ : Disjoint q₂.1 q₂.2.2.1 := disjoint_compl_right.mono_right hSU₂
    have hp₁ := core_even_mul_props hdisj₁ hC₁ (pairToPerm_isEvenOn h1₁ h2₁)
    have hp₂ := core_even_mul_props hdisj₂ hC₂ (pairToPerm_isEvenOn h1₂ h2₂)
    have hcharU : ∀ (q : Tup) (hC : IsOddCore q.1 q.2.1) (hSU : q.2.2.1 ⊆ q.1ᶜ)
        (h1 : IsMatch q.2.2.1 q.2.2.2.1) (h2 : IsMatch q.2.2.1 q.2.2.2.2) (x : Fin n),
        x ∈ q.1 ↔ 3 ≤ cycLen (q.2.1 * pairToPerm h1 h2) x ∧ Odd (cycLen (q.2.1 * pairToPerm h1 h2) x) := by
      intro q hC hSU h1 h2 x
      have hd : Disjoint q.1 q.2.2.1 := disjoint_compl_right.mono_right hSU
      have hp := core_even_mul_props hd hC (pairToPerm_isEvenOn h1 h2)
      have hev := pairToPerm_isEvenOn h1 h2
      constructor
      · intro hx; rw [(hp.1 x hx).2]; exact hC.2 x hx
      · intro ⟨h3, hodd⟩; by_contra hxU
        by_cases hxS : x ∈ q.2.2.1
        · rw [(hp.2.1 x hxS).2] at hodd; exact (Nat.not_odd_iff_even.mpr (hev.2 x hxS).2) hodd
        · have h1' := (cycLen_eq_one_iff _ x).mpr (hp.2.2 x hxU hxS); omega
    have hUeq : q₁.1 = q₂.1 := by
      ext x; rw [hcharU q₁ hC₁ hSU₁ h1₁ h2₁, hcharU q₂ hC₂ hSU₂ h1₂ h2₂, hfeq]
    have hcharS : ∀ (q : Tup) (hC : IsOddCore q.1 q.2.1) (hSU : q.2.2.1 ⊆ q.1ᶜ)
        (h1 : IsMatch q.2.2.1 q.2.2.2.1) (h2 : IsMatch q.2.2.1 q.2.2.2.2) (x : Fin n),
        x ∈ q.2.2.1 ↔ x ∉ q.1 ∧ (q.2.1 * pairToPerm h1 h2) x ≠ x := by
      intro q hC hSU h1 h2 x
      have hd : Disjoint q.1 q.2.2.1 := disjoint_compl_right.mono_right hSU
      have hp := core_even_mul_props hd hC (pairToPerm_isEvenOn h1 h2)
      have hev := pairToPerm_isEvenOn h1 h2
      constructor
      · intro hxS; exact ⟨Finset.disjoint_right.mp hd hxS, by rw [(hp.2.1 x hxS).1]; exact (hev.2 x hxS).1⟩
      · intro ⟨hxU, hne⟩; by_contra hxS; exact hne (hp.2.2 x hxU hxS)
    have hSeq : q₁.2.2.1 = q₂.2.2.1 := by
      ext x; rw [hcharS q₁ hC₁ hSU₁ h1₁ h2₁, hcharS q₂ hC₂ hSU₂ h1₂ h2₂, hUeq, hfeq]
    have hCeq : q₁.2.1 = q₂.2.1 := Equiv.ext fun x => by
      by_cases hxU : x ∈ q₁.1
      · have hxU₂ : x ∈ q₂.1 := hUeq ▸ hxU
        rw [← (hp₁.1 x hxU).1, ← (hp₂.1 x hxU₂).1, hfeq]
      · have hxU₂ : x ∉ q₂.1 := hUeq ▸ hxU
        rw [hC₁.1 x hxU, hC₂.1 x hxU₂]
    have hτeq : pairToPerm h1₁ h2₁ = pairToPerm h1₂ h2₂ := by
      apply mul_left_cancel (a := q₁.2.1); rw [hfeq, hCeq]
    have hrec₁ := pairToPerm_recover h1₁ h2₁
    have hrec₂ := pairToPerm_recover h1₂ h2₂
    have hπ₁eq : q₁.2.2.2.1 = q₂.2.2.2.1 := Equiv.ext fun x => by
      by_cases hxS : x ∈ q₁.2.2.1
      · rw [hrec₁.1 x hxS, hrec₂.1 x (hSeq ▸ hxS), hτeq]
      · rw [h1₁.2.2 x hxS, h1₂.2.2 x (hSeq ▸ hxS)]
    have hπ₂eq : q₁.2.2.2.2 = q₂.2.2.2.2 := Equiv.ext fun x => by
      by_cases hxS : x ∈ q₁.2.2.1
      · rw [hrec₁.2 x hxS, hrec₂.2 x (hSeq ▸ hxS), hτeq]
      · rw [h2₁.2.2 x hxS, h2₂.2.2 x (hSeq ▸ hxS)]
    rcases q₁ with ⟨u1, c1, s1, p11, p12⟩
    rcases q₂ with ⟨u2, c2, s2, p21, p22⟩
    dsimp only at hUeq hCeq hSeq hπ₁eq hπ₂eq
    subst hUeq hCeq hSeq hπ₁eq hπ₂eq; rfl
  calc ∑ q ∈ T, coreWeight V q.1 q.2.1 * (matchWeight V q.2.2.1 q.2.2.2.1 * matchWeight V q.2.2.1 q.2.2.2.2)
      = ∑ q ∈ T, ∏ x : Fin n, V x (f q x) := Finset.sum_congr rfl hwt
    _ = ∑ σ ∈ T.image f, ∏ x : Fin n, V x (σ x) :=
        (Finset.sum_image (f := fun σ => ∏ x : Fin n, V x (σ x)) hinj).symm
    _ ≤ ∑ σ : Perm (Fin n), ∏ x : Fin n, V x (σ x) :=
        Finset.sum_le_univ_sum_of_nonneg fun σ => Finset.prod_nonneg fun x _ => hV_nn x (σ x)

private def evenToMatch1 (S : Finset (Fin n)) (τ : Perm (Fin n)) : Fin n → Fin n :=
  fun x => if x ∈ S then (if Even (posInOrb τ x) then τ x else τ⁻¹ x) else x

private def evenToMatch2 (S : Finset (Fin n)) (τ : Perm (Fin n)) : Fin n → Fin n :=
  fun x => if x ∈ S then (if Odd (posInOrb τ x) then τ x else τ⁻¹ x) else x

private lemma evenToMatch_invol {S : Finset (Fin n)} {τ : Perm (Fin n)} (hτ : IsEvenOn S τ) :
    (∀ x, evenToMatch1 S τ (evenToMatch1 S τ x) = x) ∧
    (∀ x, evenToMatch2 S τ (evenToMatch2 S τ x) = x) := by
  have hτ_mem : ∀ x ∈ S, τ x ∈ S := fun x hx => by
    by_contra hnot; exact (hτ.2 x hx).1 (τ.injective (hτ.1 (τ x) hnot))
  have hτi_mem : ∀ x ∈ S, τ⁻¹ x ∈ S := fun x hx => by
    by_contra hnot
    have h1 := hτ.1 (τ⁻¹ x) hnot
    have h2 : x = τ⁻¹ x := (by simpa using h1.symm : τ⁻¹ x = x).symm
    exact hnot (h2 ▸ hx)
  have hpar_add : ∀ x ∈ S, Even (posInOrb τ (τ x)) ↔ ¬ Even (posInOrb τ x) := fun x hx => by
    obtain ⟨r, hr⟩ := (hτ.2 x hx).2
    have hL : cycLen τ x = 2 * r := by omega
    rw [posInOrb_apply, hL]
    have h1 : (posInOrb τ x + 1) % (2 * r) % 2 = (posInOrb τ x + 1) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨r, by omega⟩
    simp only [Nat.even_iff, h1]; omega
  have hpar_sub : ∀ x ∈ S, Even (posInOrb τ (τ⁻¹ x)) ↔ ¬ Even (posInOrb τ x) := fun x hx => by
    have h1 := hpar_add (τ⁻¹ x) (hτi_mem x hx)
    rw [perm_apply_inv] at h1; tauto
  constructor
  · intro x
    by_cases hx : x ∈ S
    · simp only [evenToMatch1, hx, ite_true]
      by_cases he : Even (posInOrb τ x)
      · rw [ite_eq_left he, ite_eq_left (hτ_mem x hx), ite_eq_right ((hpar_add x hx).mp.mt (not_not.mpr he))]; simp
      · rw [ite_eq_right he, ite_eq_left (hτi_mem x hx), ite_eq_left ((hpar_sub x hx).mpr he)]; simp
    · simp [evenToMatch1, hx]
  · intro x
    by_cases hx : x ∈ S
    · simp only [evenToMatch2, hx, ite_true]
      by_cases ho : Odd (posInOrb τ x)
      · have hne : ¬ Even (posInOrb τ x) := Nat.not_even_iff_odd.mpr ho
        have hno1 : ¬ Odd (posInOrb τ (τ x)) := Nat.not_odd_iff_even.mpr ((hpar_add x hx).mpr hne)
        rw [ite_eq_left ho, ite_eq_left (hτ_mem x hx), ite_eq_right hno1]; simp
      · have he : Even (posInOrb τ x) := Nat.not_odd_iff_even.mp ho
        have ho1 : Odd (posInOrb τ (τ⁻¹ x)) :=
          Nat.not_even_iff_odd.mp fun h => ((hpar_sub x hx).mp h) he
        rw [ite_eq_right ho, ite_eq_left (hτi_mem x hx), ite_eq_left ho1]; simp
    · simp [evenToMatch2, hx]

-- Top-level helpers for the minor bijection (keeps local contexts small and fast!)
private def pathPos (σ : Perm (Fin n)) (j x : Fin n) : ℕ :=
  if h : x ∈ cycOrb σ j then Nat.find (Finset.mem_image.mp h) else 0

private lemma pathPos_lt {σ : Perm (Fin n)} {j x : Fin n} (hx : x ∈ cycOrb σ j) :
    pathPos σ j x < cycLen σ j := by
  simp only [pathPos, dite_eq_left hx]
  exact Finset.mem_range.mp (Nat.find_spec (Finset.mem_image.mp hx)).1

private lemma pow_pathPos {σ : Perm (Fin n)} {j x : Fin n} (hx : x ∈ cycOrb σ j) :
    (σ ^ pathPos σ j x) j = x := by
  simp only [pathPos, dite_eq_left hx]
  exact (Nat.find_spec (Finset.mem_image.mp hx)).2

private lemma pathPos_pow {σ : Perm (Fin n)} {j : Fin n} {r : ℕ} (hr : r < cycLen σ j) :
    (σ ^ r) j ∈ cycOrb σ j ∧ pathPos σ j ((σ ^ r) j) = r := by
  have hmem : (σ ^ r) j ∈ cycOrb σ j := Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
  refine ⟨hmem, ?_⟩
  exact pow_inj_lt_cycLen (pathPos_lt hmem) hr (pow_pathPos hmem)

private lemma path_end {σ : Perm (Fin n)} {i j : Fin n} (hij : i ≠ j) (hσij : σ i = j) :
    1 ≤ cycLen σ j - 1 ∧ (σ ^ (cycLen σ j - 1)) j = i := by
  have hL2 : 2 ≤ cycLen σ j := by
    have hne : σ j ≠ j := fun h => hij (σ.injective (hσij.trans h.symm))
    have hpos := cycLen_pos σ j
    have hne1 : cycLen σ j ≠ 1 := fun h => hne ((cycLen_eq_one_iff σ j).mp h)
    omega
  refine ⟨by omega, ?_⟩
  apply σ.injective
  rw [hσij, ← Equiv.Perm.mul_apply, ← pow_succ', show cycLen σ j - 1 + 1 = cycLen σ j by omega,
    pow_cycLen]

private def encU (σ : Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => x ∉ cycOrb σ j ∧ 3 ≤ cycLen σ x ∧ Odd (cycLen σ x)

private def encSrest (σ : Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => x ∉ cycOrb σ j ∧ σ x ≠ x ∧ Even (cycLen σ x)

private lemma rest_inv (σ : Perm (Fin n)) (j x : Fin n) :
    (x ∈ encU σ j ↔ σ x ∈ encU σ j) ∧ (x ∈ encSrest σ j ↔ σ x ∈ encSrest σ j) := by
  have hP_inv : x ∈ cycOrb σ j ↔ σ x ∈ cycOrb σ j := by
    simp only [mem_cycOrb_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · rintro ⟨k, hk⟩
      have hlen := cycLen_pos σ j
      refine ⟨k + cycLen σ j - 1, ?_⟩
      apply σ.injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show k + cycLen σ j - 1 + 1 = k + cycLen σ j by omega,
        pow_add, Equiv.Perm.mul_apply, pow_cycLen, hk]
  constructor
  · simp only [encU, Finset.mem_filter, Finset.mem_univ, true_and, hP_inv, cycLen_apply]
  · have hfix : σ x ≠ x ↔ σ (σ x) ≠ σ x := ⟨fun h e => h (σ.injective e), fun h e => h (congrArg σ e)⟩
    simp only [encSrest, Finset.mem_filter, Finset.mem_univ, true_and, hP_inv, hfix, cycLen_apply]

private def encC (σ : Perm (Fin n)) (j : Fin n) : Perm (Fin n) :=
  Equiv.ofBijective (fun x => if x ∈ encU σ j then σ x else x)
    ((Finite.injective_iff_bijective).mp fun x y hxy => by
      split_ifs at hxy with hx hy hy
      · exact σ.injective hxy
      · exact absurd ((rest_inv σ j x).1.mp hx) (hxy ▸ hy)
      · exact absurd ((rest_inv σ j y).1.mp hy) (hxy.symm ▸ hx)
      · exact hxy)

private def encτ (σ : Perm (Fin n)) (j : Fin n) : Perm (Fin n) :=
  Equiv.ofBijective (fun x => if x ∈ encSrest σ j then σ x else x)
    ((Finite.injective_iff_bijective).mp fun x y hxy => by
      split_ifs at hxy with hx hy hy
      · exact σ.injective hxy
      · exact absurd ((rest_inv σ j x).2.mp hx) (hxy ▸ hy)
      · exact absurd ((rest_inv σ j y).2.mp hy) (hxy.symm ▸ hx)
      · exact hxy)

private lemma encCτ_valid (σ : Perm (Fin n)) (j : Fin n) :
    IsOddCore (encU σ j) (encC σ j) ∧ IsEvenOn (encSrest σ j) (encτ σ j) := by
  have hpowC : ∀ x ∈ encU σ j, ∀ k : ℕ, ((encC σ j) ^ k) x = (σ ^ k) x := fun x hx k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkU : (σ ^ k) x ∈ encU σ j := by
        clear ih; induction k with
        | zero => simpa using hx
        | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact (rest_inv σ j _).1.mp ihm
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (if (σ ^ k) x ∈ encU σ j then σ ((σ ^ k) x) else (σ ^ k) x) = _
      rw [ite_eq_left hkU, pow_succ', Equiv.Perm.mul_apply]
  have hpowτ : ∀ x ∈ encSrest σ j, ∀ k : ℕ, ((encτ σ j) ^ k) x = (σ ^ k) x := fun x hx k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkS : (σ ^ k) x ∈ encSrest σ j := by
        clear ih; induction k with
        | zero => simpa using hx
        | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact (rest_inv σ j _).2.mp ihm
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change (if (σ ^ k) x ∈ encSrest σ j then σ ((σ ^ k) x) else (σ ^ k) x) = _
      rw [ite_eq_left hkS, pow_succ', Equiv.Perm.mul_apply]
  constructor
  · refine ⟨fun x hx => by change (if x ∈ encU σ j then σ x else x) = x; exact ite_eq_right hx, fun x hx => ?_⟩
    have hlen : cycLen (encC σ j) x = cycLen σ x := by
      have h1 : cycLen (encC σ j) x ≤ cycLen σ x :=
        Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos σ x, by rw [hpowC x hx, pow_cycLen]⟩
      have h2 : cycLen σ x ≤ cycLen (encC σ j) x :=
        Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos (encC σ j) x, by rw [← hpowC x hx, pow_cycLen]⟩
      omega
    rw [hlen]; exact (Finset.mem_filter.mp hx).2.2
  · refine ⟨fun x hx => by change (if x ∈ encSrest σ j then σ x else x) = x; exact ite_eq_right hx, fun x hx => ?_⟩
    have hlen : cycLen (encτ σ j) x = cycLen σ x := by
      have h1 : cycLen (encτ σ j) x ≤ cycLen σ x :=
        Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos σ x, by rw [hpowτ x hx, pow_cycLen]⟩
      have h2 : cycLen σ x ≤ cycLen (encτ σ j) x :=
        Nat.find_min' (exists_pos_pow_eq _ x) ⟨cycLen_pos (encτ σ j) x, by rw [← hpowτ x hx, pow_cycLen]⟩
      omega
    have hne : encτ σ j x ≠ x := by
      change (if x ∈ encSrest σ j then σ x else x) ≠ x
      rw [ite_eq_left hx]; exact (Finset.mem_filter.mp hx).2.2.1
    rw [hlen]; exact ⟨hne, (Finset.mem_filter.mp hx).2.2.2⟩

private def pEvenFn (σ : Perm (Fin n)) (j x : Fin n) : Fin n :=
  if x ∈ cycOrb σ j then
    let r := pathPos σ j x
    if Even r then (if r + 1 ≤ cycLen σ j - 1 then σ x else x) else σ⁻¹ x
  else x

private def pOddFn (σ : Perm (Fin n)) (j x : Fin n) : Fin n :=
  if x ∈ cycOrb σ j then
    let r := pathPos σ j x
    if Odd r then (if r + 1 ≤ cycLen σ j - 1 then σ x else x) else (if 0 < r then σ⁻¹ x else x)
  else x

private lemma path_invol (σ : Perm (Fin n)) (j : Fin n) :
    (∀ x, pEvenFn σ j (pEvenFn σ j x) = x) ∧ (∀ x, pOddFn σ j (pOddFn σ j x) = x) := by
  let L := cycLen σ j - 1
  have hposL : 0 < cycLen σ j := cycLen_pos σ j
  constructor
  · intro x
    by_cases hx : x ∈ cycOrb σ j
    · have hrlt := pathPos_lt hx
      have hrx := pow_pathPos hx
      simp only [pEvenFn, hx, ite_true]
      by_cases he : Even (pathPos σ j x)
      · rw [ite_eq_left he]
        by_cases hlt : pathPos σ j x + 1 ≤ L
        · rw [ite_eq_left hlt]
          have hσx : σ x = (σ ^ (pathPos σ j x + 1)) j := by rw [pow_succ', Equiv.Perm.mul_apply, hrx]
          obtain ⟨hmem1, hpos1⟩ := pathPos_pow (σ := σ) (j := j) (r := pathPos σ j x + 1) (by omega)
          rw [← hσx] at hmem1 hpos1
          have hne1 : ¬ Even (pathPos σ j (σ x)) := by rw [hpos1, Nat.even_iff]; obtain ⟨k, hk⟩ := he; omega
          rw [ite_eq_left hmem1, ite_eq_right hne1, perm_inv_apply]
        · rw [ite_eq_right hlt, ite_eq_left hx, ite_eq_left he, ite_eq_right hlt]
      · rw [ite_eq_right he]
        have hrpos : 1 ≤ pathPos σ j x := by
          by_contra h0; push Not at h0
          exact he (show pathPos σ j x = 0 by omega ▸ ⟨0, rfl⟩)
        have hσix : σ⁻¹ x = (σ ^ (pathPos σ j x - 1)) j := by
          apply σ.injective
          rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hrpos, hrx]
        obtain ⟨hmem1, hpos1⟩ := pathPos_pow (σ := σ) (j := j) (r := pathPos σ j x - 1) (by omega)
        rw [← hσix] at hmem1 hpos1
        have he1 : Even (pathPos σ j (σ⁻¹ x)) := by
          rw [hpos1]; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he; exact ⟨k, by omega⟩
        have hlt1 : pathPos σ j (σ⁻¹ x) + 1 ≤ L := by rw [hpos1]; omega
        rw [ite_eq_left hmem1, ite_eq_left he1, ite_eq_left hlt1, perm_apply_inv]
    · simp [pEvenFn, hx]
  · intro x
    by_cases hx : x ∈ cycOrb σ j
    · have hrlt := pathPos_lt hx
      have hrx := pow_pathPos hx
      simp only [pOddFn, hx, ite_true]
      by_cases ho : Odd (pathPos σ j x)
      · rw [ite_eq_left ho]
        by_cases hlt : pathPos σ j x + 1 ≤ L
        · rw [ite_eq_left hlt]
          have hσx : σ x = (σ ^ (pathPos σ j x + 1)) j := by rw [pow_succ', Equiv.Perm.mul_apply, hrx]
          obtain ⟨hmem1, hpos1⟩ := pathPos_pow (σ := σ) (j := j) (r := pathPos σ j x + 1) (by omega)
          rw [← hσx] at hmem1 hpos1
          have hno1 : ¬ Odd (pathPos σ j (σ x)) := by
            rw [hpos1]; obtain ⟨k, hk⟩ := ho; exact Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩
          have hgt0 : 0 < pathPos σ j (σ x) := by rw [hpos1]; omega
          rw [ite_eq_left hmem1, ite_eq_right hno1, ite_eq_left hgt0, perm_inv_apply]
        · rw [ite_eq_right hlt, ite_eq_left hx, ite_eq_left ho, ite_eq_right hlt]
      · rw [ite_eq_right ho]
        by_cases hr0 : 0 < pathPos σ j x
        · rw [ite_eq_left hr0]
          have hσix : σ⁻¹ x = (σ ^ (pathPos σ j x - 1)) j := by
            apply σ.injective
            rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hr0, hrx]
          obtain ⟨hmem1, hpos1⟩ := pathPos_pow (σ := σ) (j := j) (r := pathPos σ j x - 1) (by omega)
          rw [← hσix] at hmem1 hpos1
          have ho1 : Odd (pathPos σ j (σ⁻¹ x)) := by
            rw [hpos1]; obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho; exact ⟨k - 1, by omega⟩
          have hlt1 : pathPos σ j (σ⁻¹ x) + 1 ≤ L := by rw [hpos1]; omega
          rw [ite_eq_left hmem1, ite_eq_left ho1, ite_eq_left hlt1, perm_apply_inv]
        · rw [ite_eq_right hr0, ite_eq_left hx, ite_eq_right ho, ite_eq_right hr0]
    · simp [pOddFn, hx]

private def combFn1 (σ : Perm (Fin n)) (j : Fin n) (flag : Bool) (x : Fin n) : Fin n :=
  if x ∈ cycOrb σ j then (if flag then pOddFn σ j x else pEvenFn σ j x)
  else evenToMatch1 (encSrest σ j) (encτ σ j) x

private def combFn2 (σ : Perm (Fin n)) (j : Fin n) (flag : Bool) (x : Fin n) : Fin n :=
  if x ∈ cycOrb σ j then (if flag then pEvenFn σ j x else pOddFn σ j x)
  else evenToMatch2 (encSrest σ j) (encτ σ j) x

private lemma combFn_invol (σ : Perm (Fin n)) (j : Fin n) (flag : Bool) :
    (∀ x, combFn1 σ j flag (combFn1 σ j flag x) = x) ∧
    (∀ x, combFn2 σ j flag (combFn2 σ j flag x) = x) := by
  obtain ⟨hpe, hpo⟩ := path_invol σ j
  obtain ⟨hm1, hm2⟩ := evenToMatch_invol (encCτ_valid σ j).2
  have hpe_mem : ∀ x ∈ cycOrb σ j, pEvenFn σ j x ∈ cycOrb σ j := fun x hx => by
    have hrlt := pathPos_lt hx; have hrx := pow_pathPos hx
    simp only [pEvenFn, hx, ite_true]
    split_ifs with he hlt
    · have : σ x = (σ ^ (pathPos σ j x + 1)) j := by rw [pow_succ', Equiv.Perm.mul_apply, hrx]
      rw [this]; exact (pathPos_pow (by omega)).1
    · exact hx
    · have hrpos : 1 ≤ pathPos σ j x := by
        by_contra h0; exact he (show pathPos σ j x = 0 by omega ▸ ⟨0, rfl⟩)
      have : σ⁻¹ x = (σ ^ (pathPos σ j x - 1)) j := by
        apply σ.injective
        rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hrpos, hrx]
      rw [this]; exact (pathPos_pow (by omega)).1
  have hpo_mem : ∀ x ∈ cycOrb σ j, pOddFn σ j x ∈ cycOrb σ j := fun x hx => by
    have hrlt := pathPos_lt hx; have hrx := pow_pathPos hx
    simp only [pOddFn, hx, ite_true]
    split_ifs with ho hlt hr0
    · have : σ x = (σ ^ (pathPos σ j x + 1)) j := by rw [pow_succ', Equiv.Perm.mul_apply, hrx]
      rw [this]; exact (pathPos_pow (by omega)).1
    · exact hx
    · have : σ⁻¹ x = (σ ^ (pathPos σ j x - 1)) j := by
        apply σ.injective
        rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hr0, hrx]
      rw [this]; exact (pathPos_pow (by omega)).1
    · exact hx
  have hrest_not_P : ∀ x ∉ cycOrb σ j,
      evenToMatch1 (encSrest σ j) (encτ σ j) x ∉ cycOrb σ j ∧
      evenToMatch2 (encSrest σ j) (encτ σ j) x ∉ cycOrb σ j := fun x hx => by
    by_cases hxs : x ∈ encSrest σ j
    · have hτ_mem : ∀ y ∈ encSrest σ j, encτ σ j y ∈ encSrest σ j := fun y hy => by
        change (if y ∈ encSrest σ j then σ y else y) ∈ encSrest σ j
        rw [ite_eq_left hy]; exact (rest_inv σ j y).2.mp hy
      have hτi_mem : ∀ y ∈ encSrest σ j, (encτ σ j)⁻¹ y ∈ encSrest σ j := fun y hy => by
        by_contra hnot
        have h1 := (encCτ_valid σ j).2.1 _ hnot
        have h2 : y = (encτ σ j)⁻¹ y := (by simpa using h1.symm : (encτ σ j)⁻¹ y = y).symm
        exact hnot (h2 ▸ hy)
      have hdisj : ∀ y ∈ encSrest σ j, y ∉ cycOrb σ j := fun y hy => (Finset.mem_filter.mp hy).2.1
      constructor
      · dsimp only [evenToMatch1]; rw [ite_eq_left hxs]; split_ifs
        · exact hdisj _ (hτ_mem x hxs)
        · exact hdisj _ (hτi_mem x hxs)
      · dsimp only [evenToMatch2]; rw [ite_eq_left hxs]; split_ifs
        · exact hdisj _ (hτ_mem x hxs)
        · exact hdisj _ (hτi_mem x hxs)
    · simp [evenToMatch1, evenToMatch2, hxs, hx]
  constructor
  · intro x
    by_cases hx : x ∈ cycOrb σ j
    · simp only [combFn1, hx, ite_true]
      cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [ite_eq_left (hpe_mem x hx), hpe x]
      · rw [ite_eq_left (hpo_mem x hx), hpo x]
    · simp only [combFn1, hx, ite_false, (hrest_not_P x hx).1, hm1 x]
  · intro x
    by_cases hx : x ∈ cycOrb σ j
    · simp only [combFn2, hx, ite_true]
      cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [ite_eq_left (hpo_mem x hx), hpo x]
      · rw [ite_eq_left (hpe_mem x hx), hpe x]
    · simp only [combFn2, hx, ite_false, (hrest_not_P x hx).2, hm2 x]

private def combPerm1 (σ : Perm (Fin n)) (j : Fin n) (flag : Bool) : Perm (Fin n) :=
  Equiv.ofBijective (combFn1 σ j flag) (Function.Involutive.bijective (combFn_invol σ j flag).1)

private def combPerm2 (σ : Perm (Fin n)) (j : Fin n) (flag : Bool) : Perm (Fin n) :=
  Equiv.ofBijective (combFn2 σ j flag) (Function.Involutive.bijective (combFn_invol σ j flag).2)

private lemma evenToMatch_reconst (σ : Perm (Fin n)) (j : Fin n) :
    let m1 : Perm (Fin n) := Equiv.ofBijective (evenToMatch1 (encSrest σ j) (encτ σ j))
      (Function.Involutive.bijective (evenToMatch_invol (encCτ_valid σ j).2).1)
    let m2 : Perm (Fin n) := Equiv.ofBijective (evenToMatch2 (encSrest σ j) (encτ σ j))
      (Function.Involutive.bijective (evenToMatch_invol (encCτ_valid σ j).2).2)
    ∀ x, encτ σ j x = pairToEven (encSrest σ j) m1 m2 x := by
  intro m1 m2 x
  let τ := encτ σ j
  have hτe := (encCτ_valid σ j).2
  by_cases hxs : x ∈ encSrest σ j
  · have h1M : IsMatch (encSrest σ j) m1 := by
      refine ⟨(evenToMatch_invol hτe).1, fun y hy => ?_, fun y hy => by
        change evenToMatch1 _ _ y = y; simp [evenToMatch1, hy]⟩
      change evenToMatch1 _ _ y ≠ y; simp only [evenToMatch1, hy, ite_true]
      split_ifs
      · exact (hτe.2 y hy).1
      · exact fun h => (hτe.2 y hy).1 (by have h' := congrArg τ h; rw [perm_apply_inv] at h'; exact h'.symm)
    have h2M : IsMatch (encSrest σ j) m2 := by
      refine ⟨(evenToMatch_invol hτe).2, fun y hy => ?_, fun y hy => by
        change evenToMatch2 _ _ y = y; simp [evenToMatch2, hy]⟩
      change evenToMatch2 _ _ y ≠ y; simp only [evenToMatch2, hy, ite_true]
      split_ifs
      · exact (hτe.2 y hy).1
      · exact fun h => (hτe.2 y hy).1 (by have h' := congrArg τ h; rw [perm_apply_inv] at h'; exact h'.symm)
    set x₀ := orbMin τ x
    have hx₀S : x₀ ∈ encSrest σ j := by
      obtain ⟨k, hk⟩ := mem_cycOrb_iff.mp (orbMin_mem_cycOrb τ x)
      change orbMin τ x ∈ encSrest σ j
      rw [← hk]
      clear hk
      induction k with
      | zero => simpa using hxs
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change (if _ ∈ encSrest σ j then σ _ else _) ∈ encSrest σ j
        rw [ite_eq_left ih]; exact (rest_inv σ j _).2.mp ih
    have hτ_pow : ∀ k : ℕ,
        ((m2 * m1) ^ k) x₀ = (τ ^ (2 * k)) x₀ ∧
        m1 (((m2 * m1) ^ k) x₀) = (τ ^ (2 * k + 1)) x₀ := by
      obtain ⟨r, hr⟩ := (hτe.2 x₀ hx₀S).2
      have hpowS : ∀ t : ℕ, (τ ^ t) x₀ ∈ encSrest σ j := fun t => by
        induction t with
        | zero => simpa using hx₀S
        | succ t ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          change (if _ ∈ encSrest σ j then σ _ else _) ∈ encSrest σ j
          rw [ite_eq_left ih]; exact (rest_inv σ j _).2.mp ih
      have hpos_mod : ∀ t : ℕ, posInOrb τ ((τ ^ t) x₀) = t % cycLen τ x₀ := fun t => by
        have hlen : cycLen τ ((τ ^ t) x₀) = cycLen τ x₀ := cycLen_pow τ x₀ t
        apply posInOrb_eq_of_pow (by rw [hlen]; exact Nat.mod_lt _ (cycLen_pos τ x₀))
        have hmin_t : orbMin τ ((τ ^ t) x₀) = x₀ := by
          rw [orbMin_eq_of_mem (mem_cycOrb_iff.mpr ⟨t, rfl⟩)]
          exact orbMin_eq_of_mem (orbMin_mem_cycOrb τ x)
        rw [hmin_t, ← pow_mod_cycLen]
      have hstep_ev : ∀ t : ℕ, Even t → m1 ((τ ^ t) x₀) = (τ ^ (t + 1)) x₀ := fun t ht => by
        change evenToMatch1 (encSrest σ j) τ ((τ ^ t) x₀) = _
        dsimp only [evenToMatch1]
        rw [ite_eq_left (hpowS t), hpos_mod t]
        have hEm : Even (t % cycLen τ x₀) := by
          rw [Nat.even_iff, show cycLen τ x₀ = 2 * r by rw [hr]; omega, Nat.mod_mod_of_dvd _ ⟨r, by omega⟩]
          exact Nat.even_iff.mp ht
        rw [ite_eq_left hEm, pow_succ', Equiv.Perm.mul_apply]
      have hstep_od : ∀ t : ℕ, Odd t → m2 ((τ ^ t) x₀) = (τ ^ (t + 1)) x₀ := fun t ht => by
        change evenToMatch2 (encSrest σ j) τ ((τ ^ t) x₀) = _
        dsimp only [evenToMatch2]
        rw [ite_eq_left (hpowS t), hpos_mod t]
        have hOm : Odd (t % cycLen τ x₀) := by
          rw [Nat.odd_iff, show cycLen τ x₀ = 2 * r by rw [hr]; omega, Nat.mod_mod_of_dvd _ ⟨r, by omega⟩]
          exact Nat.odd_iff.mp ht
        rw [ite_eq_left hOm, pow_succ', Equiv.Perm.mul_apply]
      intro k
      induction k with
      | zero => exact ⟨rfl, by simpa using hstep_ev 0 ⟨0, rfl⟩⟩
      | succ k ih =>
        have hev : ((m2 * m1) ^ (k + 1)) x₀ = (τ ^ (2 * (k + 1))) x₀ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
          change m2 (m1 (((m2 * m1) ^ k) x₀)) = _
          rw [ih.2, hstep_od (2 * k + 1) ⟨k, rfl⟩]; rfl
        exact ⟨hev, by rw [hev]; exact hstep_ev (2 * (k + 1)) ⟨k + 1, by omega⟩⟩
    have hd_eq : dihOrb m1 m2 x₀ = cycOrb τ x₀ := by
      ext y; rw [mem_dihOrb_iff, mem_cycOrb_iff]
      constructor
      · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨2 * k, (hτ_pow k).1.symm⟩
        · exact ⟨2 * k + 1, (hτ_pow k).2.symm⟩
      · rintro ⟨t, rfl⟩
        rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact Or.inl ⟨k, by rw [(hτ_pow k).1, show 2 * k = t by omega]⟩
        · exact Or.inr ⟨k, by rw [(hτ_pow k).2, hk]⟩
    have hd_x : dihOrb m1 m2 x = cycOrb τ x := by
      rw [dihOrb_eq_of_mem h1M h2M (hd_eq.symm ▸ mem_cycOrb_orbMin τ x), hd_eq,
        cycOrb_eq_of_mem (orbMin_mem_cycOrb τ x)]
    have hmin_eq : (dihOrb m1 m2 x).min' ⟨x, dihOrb_self m1 m2 x⟩ = x₀ := by
      simp only [hd_x, x₀, orbMin]
    simp only [pairToEven, hxs, ite_true, hmin_eq]
    have hx_pow : (τ ^ posInOrb τ x) x₀ = x := pow_posInOrb τ x
    rcases Nat.even_or_odd (posInOrb τ x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hmem : x ∈ cycOrb (m2 * m1) x₀ :=
        mem_cycOrb_iff.mpr ⟨k, by rw [(hτ_pow k).1, show 2 * k = posInOrb τ x by omega, hx_pow]⟩
      rw [ite_eq_left hmem]
      change τ x = evenToMatch1 (encSrest σ j) τ x
      dsimp only [evenToMatch1]
      rw [ite_eq_left hxs, ite_eq_left (show Even (posInOrb τ x) from ⟨k, hk⟩)]
    · have hnot : x ∉ cycOrb (m2 * m1) x₀ := by
        intro hm; obtain ⟨m, hm⟩ := mem_cycOrb_iff.mp hm
        exact even_odd_disjoint h1M h2M x₀ hx₀S k m (by rw [(hτ_pow k).2, ← hk, hx_pow, hm])
      rw [ite_eq_right hnot]
      change τ x = evenToMatch2 (encSrest σ j) τ x
      dsimp only [evenToMatch2]
      rw [ite_eq_left hxs, ite_eq_left (show Odd (posInOrb τ x) from ⟨k, hk⟩)]
  · rw [hτe.1 x hxs]; simp [pairToEven, hxs]

private lemma combPerm_valid {σ : Perm (Fin n)} {i j : Fin n} (hij : i ≠ j) (hσij : σ i = j)
    (flag : Bool) :
    let π₁ := combPerm1 σ j flag
    let π₂ := combPerm2 σ j flag
    let S₁ := Finset.univ.filter fun x => π₁ x ≠ x
    let S := symmDiff S₁ {i}
    (i ∉ encU σ j ∧ j ∉ encU σ j) ∧ IsOddCore (encU σ j) (encC σ j) ∧
      S ⊆ (encU σ j)ᶜ ∧ IsMatch (symmDiff S {i}) π₁ ∧ IsMatch (symmDiff S {j}) π₂ := by
  intro π₁ π₂ S₁ S
  obtain ⟨hL1, hLend⟩ := path_end hij hσij
  let L := cycLen σ j - 1
  have hL_lt : L < cycLen σ j := by have := cycLen_pos σ j; omega
  have hiP : i ∈ cycOrb σ j := hLend ▸ (pathPos_pow hL_lt).1
  have hjP : j ∈ cycOrb σ j := mem_cycOrb_self σ j
  have hi_pos : pathPos σ j i = L := by rw [← hLend]; exact (pathPos_pow hL_lt).2
  have hj_pos : pathPos σ j j = 0 := (pathPos_pow (cycLen_pos σ j)).2
  have hne_on_P : ∀ x ∈ cycOrb σ j, σ x ≠ x ∧ σ⁻¹ x ≠ x := fun x hx => by
    have hne : σ x ≠ x := fun h => by
      have h1 := (cycLen_eq_one_iff σ x).mpr h
      obtain ⟨m, hm⟩ := mem_cycOrb_iff.mp hx
      rw [← hm, cycLen_pow] at h1; omega
    exact ⟨hne, fun h => hne (by simpa using congrArg σ h.symm)⟩
  have hpe_move : ∀ x ∈ cycOrb σ j, pEvenFn σ j x ≠ x ↔ (Even (pathPos σ j x) → pathPos σ j x + 1 ≤ L) := by
    intro x hx; dsimp only [pEvenFn, L]; rw [ite_eq_left hx]
    by_cases he : Even (pathPos σ j x)
    · rw [ite_eq_left he]
      by_cases hlt : pathPos σ j x + 1 ≤ cycLen σ j - 1
      · rw [ite_eq_left hlt]; exact ⟨fun _ _ => hlt, fun _ => (hne_on_P x hx).1⟩
      · rw [ite_eq_right hlt]; exact ⟨fun h => absurd rfl h, fun h => absurd (h he) hlt⟩
    · rw [ite_eq_right he]; exact ⟨fun _ h => absurd h he, fun _ => (hne_on_P x hx).2⟩
  have hpo_move : ∀ x ∈ cycOrb σ j, pOddFn σ j x ≠ x ↔
      (Odd (pathPos σ j x) → pathPos σ j x + 1 ≤ L) ∧ (¬ Odd (pathPos σ j x) → 0 < pathPos σ j x) := by
    intro x hx; dsimp only [pOddFn, L]; rw [ite_eq_left hx]
    by_cases ho : Odd (pathPos σ j x)
    · rw [ite_eq_left ho]
      by_cases hlt : pathPos σ j x + 1 ≤ cycLen σ j - 1
      · rw [ite_eq_left hlt]; exact ⟨fun _ => ⟨fun _ => hlt, fun h => absurd ho h⟩, fun _ => (hne_on_P x hx).1⟩
      · rw [ite_eq_right hlt]; exact ⟨fun h => absurd rfl h, fun h => absurd (h.1 ho) hlt⟩
    · rw [ite_eq_right ho]
      by_cases hr0 : 0 < pathPos σ j x
      · rw [ite_eq_left hr0]; exact ⟨fun _ => ⟨fun h => absurd h ho, fun _ => hr0⟩, fun _ => (hne_on_P x hx).2⟩
      · rw [ite_eq_right hr0]; exact ⟨fun h => absurd rfl h, fun h => absurd (h.2 ho) hr0⟩
  refine ⟨⟨fun h => (Finset.mem_filter.mp h).2.1 hiP, fun h => (Finset.mem_filter.mp h).2.1 hjP⟩,
    (encCτ_valid σ j).1, ?_, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_compl]; intro hxU
    have hxnotP : x ∉ cycOrb σ j := (Finset.mem_filter.mp hxU).2.1
    have hxnotSr : x ∉ encSrest σ j := fun hsr =>
      (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hsr).2.2.2) (Finset.mem_filter.mp hxU).2.2.2
    rcases Finset.mem_symmDiff.mp hx with ⟨hxS1, _⟩ | ⟨hxi, _⟩
    · have hne : combFn1 σ j flag x ≠ x := (Finset.mem_filter.mp hxS1).2
      simp only [combFn1, hxnotP, ite_false, evenToMatch1, hxnotSr, ite_false] at hne
      exact hne rfl
    · rw [Finset.mem_singleton.mp hxi] at hxnotP; exact hxnotP hiP
  · have hcancel : symmDiff S {i} = S₁ := by ext x; simp [S]
    rw [hcancel]
    refine ⟨(combFn_invol σ j flag).1, fun x hx => (Finset.mem_filter.mp hx).2, fun x hx => ?_⟩
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx; exact hx
  · have hsupp2 : ∀ x, π₂ x ≠ x ↔ x ∈ symmDiff S {j} := fun x => by
      change combFn2 σ j flag x ≠ x ↔ x ∈ symmDiff (symmDiff S₁ {i}) {j}
      have hmem_iff : x ∈ symmDiff (symmDiff S₁ {i}) {j} ↔
          ((combFn1 σ j flag x ≠ x) ↔ (x = i ↔ x = j)) := by
        simp only [Finset.mem_symmDiff, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        change ((((combFn1 σ j flag x ≠ x ∧ ¬x = i ∨ x = i ∧ ¬combFn1 σ j flag x ≠ x) ∧ ¬x = j) ∨
          (x = j ∧ ¬(combFn1 σ j flag x ≠ x ∧ ¬x = i ∨ x = i ∧ ¬combFn1 σ j flag x ≠ x)))) ↔ _
        tauto
      rw [hmem_iff]
      by_cases hxP : x ∈ cycOrb σ j
      · simp only [combFn1, combFn2, hxP, ite_true]
        have hev_m := hpe_move x hxP
        have hodd_m := hpo_move x hxP
        have hrlt := pathPos_lt hxP
        by_cases hxi : x = i
        · subst hxi
          simp only [hij, true_iff, hi_pos] at hev_m hodd_m ⊢
          have hLpos : 0 < L := by omega
          rcases Nat.even_or_odd L with hE | hO
          · have hNO : ¬ Odd L := Nat.not_odd_iff_even.mpr hE
            cases flag <;> simp [hev_m, hodd_m, hE, hNO, hLpos]
          · have hNE : ¬ Even L := Nat.not_even_iff_odd.mpr hO
            cases flag <;> simp [hev_m, hodd_m, hO, hNE]
        · by_cases hxj : x = j
          · subst hxj
            simp only [hxi, false_iff, hj_pos] at hev_m hodd_m ⊢
            have h0E : Even (0 : ℕ) := ⟨0, rfl⟩
            have h0NO : ¬ Odd (0 : ℕ) := Nat.not_odd_iff_even.mpr h0E
            have hL1' : 1 ≤ L := hL1
            cases flag <;> simp [hev_m, hodd_m, hL1', h0E, h0NO]
          · have hpos_gt : 0 < pathPos σ j x := by
              by_contra h0; have h0' : pathPos σ j x = 0 := by omega
              have := pow_pathPos hxP; rw [h0', pow_zero] at this; exact hxj this.symm
            have hpos_lt : pathPos σ j x + 1 ≤ L := by
              by_contra hlt; have hL' : pathPos σ j x = L := by omega
              have := pow_pathPos hxP; rw [hL', hLend] at this; exact hxi this.symm
            simp only [hxi, hxj, iff_self, iff_true]
            cases flag <;> simp [hev_m, hodd_m, hpos_gt, hpos_lt]
      · have hxi : x ≠ i := fun h => hxP (h ▸ hiP)
        have hxj : x ≠ j := fun h => hxP (h ▸ hjP)
        simp only [combFn1, combFn2, hxP, ite_false, hxi, hxj, iff_self, iff_true]
        have hne_τ : ∀ y ∈ encSrest σ j, encτ σ j y ≠ y ∧ (encτ σ j)⁻¹ y ≠ y := fun y hy => by
          have h1 := ((encCτ_valid σ j).2.2 y hy).1
          exact ⟨h1, fun h => h1 (by have h' := congrArg (encτ σ j) h; rw [perm_apply_inv] at h'; exact h'.symm)⟩
        by_cases hxs : x ∈ encSrest σ j
        · simp only [evenToMatch1, evenToMatch2, hxs, ite_true]
          have h1 := (hne_τ x hxs).1; have h2 := (hne_τ x hxs).2
          split_ifs
          · exact ⟨fun _ => h1, fun _ => h1⟩
          · exact ⟨fun _ => h2, fun _ => h1⟩
          · exact ⟨fun _ => h1, fun _ => h2⟩
          · exact ⟨fun _ => h2, fun _ => h2⟩
        · simp only [evenToMatch1, evenToMatch2, hxs, ite_false]
    refine ⟨(combFn_invol σ j flag).2, fun x hx => (hsupp2 x).mpr hx, fun x hx => ?_⟩
    by_contra hne; exact hx ((hsupp2 x).mp hne)

private lemma combPerm_weight {V : Matrix (Fin n) (Fin n) ℝ}
    (hV_sym : V.IsSymm) (hV_diag : ∀ k, V k k = 1) (hV_nn : ∀ a c, 0 ≤ V a c)
    {σ : Perm (Fin n)} {i j : Fin n} (hij : i ≠ j) (hσij : σ i = j) (flag : Bool) :
    let π₁ := combPerm1 σ j flag
    let π₂ := combPerm2 σ j flag
    let S₁ := Finset.univ.filter fun x => π₁ x ≠ x
    let S := symmDiff S₁ {i}
    coreWeight V (encU σ j) (encC σ j) *
      (matchWeight V (symmDiff S {i}) π₁ * matchWeight V (symmDiff S {j}) π₂) =
      ∏ k ∈ Finset.univ.erase i, V k (σ k) := by
  intro π₁ π₂ S₁ S
  obtain ⟨_, _, _, h1m, h2m⟩ := combPerm_valid hij hσij flag
  obtain ⟨hL1, hLend⟩ := path_end hij hσij
  let L := cycLen σ j - 1
  have hL_lt : L < cycLen σ j := by have := cycLen_pos σ j; omega
  have hmw_all : ∀ (T : Finset (Fin n)) (mp : Perm (Fin n)), IsMatch T mp →
      matchWeight V T mp = ∏ x : Fin n, √(V x (mp x)) := fun T mp hm => by
    unfold matchWeight
    exact Finset.prod_subset (Finset.subset_univ T) fun x _ hx => by
      rw [hm.2.2 x hx, hV_diag, Real.sqrt_one]
  rw [hmw_all _ _ h1m, hmw_all _ _ h2m]
  let P := cycOrb σ j
  let U := encU σ j
  let Sr := encSrest σ j
  let F := (P ∪ U ∪ Sr)ᶜ
  have hdPU : Disjoint P U := Finset.disjoint_right.mpr fun x hx => (Finset.mem_filter.mp hx).2.1
  have hdPSr : Disjoint P Sr := Finset.disjoint_right.mpr fun x hx => (Finset.mem_filter.mp hx).2.1
  have hdUSr : Disjoint U Sr := Finset.disjoint_left.mpr fun x hxU hxSr =>
    (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hxSr).2.2.2) (Finset.mem_filter.mp hxU).2.2.2
  have hsplit_prod : ∀ g : Fin n → ℝ,
      ∏ x : Fin n, g x = (∏ x ∈ P, g x) * (∏ x ∈ U, g x) * (∏ x ∈ Sr, g x) * (∏ x ∈ F, g x) := fun g => by
    have huniv : P ∪ U ∪ Sr ∪ F = Finset.univ := Finset.union_compl _
    rw [← huniv, Finset.prod_union disjoint_compl_right,
      Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdPSr, hdUSr⟩),
      Finset.prod_union hdPU]
  have hUF_id : ∀ x, x ∉ P → x ∉ Sr → π₁ x = x ∧ π₂ x = x := fun x hxP hxSr => by
    have hxP' : x ∉ cycOrb σ j := hxP
    have hxSr' : x ∉ encSrest σ j := hxSr
    change combFn1 σ j flag x = x ∧ combFn2 σ j flag x = x
    simp [combFn1, combFn2, hxP', evenToMatch1, evenToMatch2, hxSr']
  have hU1 : ∏ x ∈ U, √(V x (π₁ x)) = 1 := Finset.prod_eq_one fun x hx => by
    rw [(hUF_id x (Finset.disjoint_right.mp hdPU hx) (Finset.disjoint_left.mp hdUSr hx)).1, hV_diag, Real.sqrt_one]
  have hU2 : ∏ x ∈ U, √(V x (π₂ x)) = 1 := Finset.prod_eq_one fun x hx => by
    rw [(hUF_id x (Finset.disjoint_right.mp hdPU hx) (Finset.disjoint_left.mp hdUSr hx)).2, hV_diag, Real.sqrt_one]
  have hF1 : ∏ x ∈ F, √(V x (π₁ x)) = 1 := Finset.prod_eq_one fun x hx => by
    have hn := Finset.mem_compl.mp hx; simp only [Finset.mem_union, not_or] at hn
    rw [(hUF_id x hn.1.1 hn.2).1, hV_diag, Real.sqrt_one]
  have hF2 : ∏ x ∈ F, √(V x (π₂ x)) = 1 := Finset.prod_eq_one fun x hx => by
    have hn := Finset.mem_compl.mp hx; simp only [Finset.mem_union, not_or] at hn
    rw [(hUF_id x hn.1.1 hn.2).2, hV_diag, Real.sqrt_one]
  have hSr_prod : (∏ x ∈ Sr, √(V x (π₁ x))) * (∏ x ∈ Sr, √(V x (π₂ x))) = ∏ x ∈ Sr, V x (σ x) := by
    rw [← Finset.prod_mul_distrib]
    have hstep : ∀ x ∈ Sr, √(V x (π₁ x)) * √(V x (π₂ x)) =
        √(V x (encτ σ j x)) * √(V x ((encτ σ j)⁻¹ x)) := fun x hx => by
      have hxnotP : x ∉ cycOrb σ j := Finset.disjoint_right.mp hdPSr hx
      have hxSr' : x ∈ encSrest σ j := hx
      change √(V x (combFn1 σ j flag x)) * √(V x (combFn2 σ j flag x)) = _
      simp only [combFn1, combFn2, hxnotP, ite_false, evenToMatch1, evenToMatch2, hxSr', ite_true]
      by_cases he : Even (posInOrb (encτ σ j) x)
      · rw [ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
      · rw [ite_eq_right he, ite_eq_left (Nat.not_even_iff_odd.mp he), mul_comm]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
    have hτ_mem : ∀ x ∈ Sr, encτ σ j x ∈ Sr := fun x hx => by
      change (if x ∈ Sr then σ x else x) ∈ Sr; rw [ite_eq_left hx]; exact (rest_inv σ j x).2.mp hx
    have hτi_mem : ∀ x ∈ Sr, (encτ σ j)⁻¹ x ∈ Sr := fun x hx => by
      by_contra hnot
      have h1 := (encCτ_valid σ j).2.1 _ hnot
      have h2 : x = (encτ σ j)⁻¹ x := (by simpa using h1.symm : (encτ σ j)⁻¹ x = x).symm
      exact hnot (h2 ▸ hx)
    have hinv_eq : ∏ x ∈ Sr, √(V x ((encτ σ j)⁻¹ x)) = ∏ x ∈ Sr, √(V x (encτ σ j x)) := by
      refine Finset.prod_bij (fun x _ => (encτ σ j)⁻¹ x) hτi_mem
        (fun _ _ _ _ h => (encτ σ j)⁻¹.injective h)
        (fun y hy => ⟨encτ σ j y, hτ_mem y hy, by simp⟩) (fun x _ => ?_)
      rw [perm_apply_inv, hV_sym.apply]
    rw [hinv_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Real.mul_self_sqrt (hV_nn _ _)]
    change V x (if x ∈ Sr then σ x else x) = V x (σ x)
    rw [ite_eq_left hx]
  have hP_prod : (∏ x ∈ P, √(V x (π₁ x))) * (∏ x ∈ P, √(V x (π₂ x))) =
      ∏ x ∈ P.erase i, V x (σ x) := by
    rw [← Finset.prod_mul_distrib]
    have hpair_eq : ∀ x ∈ P, √(V x (π₁ x)) * √(V x (π₂ x)) =
        √(V x (pEvenFn σ j x)) * √(V x (pOddFn σ j x)) := fun x hx => by
      have hxP' : x ∈ cycOrb σ j := hx
      change √(V x (combFn1 σ j flag x)) * √(V x (combFn2 σ j flag x)) = _
      cases flag <;> simp [combFn1, combFn2, hxP', mul_comm]
    rw [Finset.prod_congr rfl hpair_eq]
    have hP_bij : ∀ g : Fin n → ℝ, ∏ x ∈ P, g x = ∏ r ∈ Finset.range (L + 1), g ((σ ^ r) j) := fun g => by
      symm
      refine Finset.prod_bij (fun r _ => (σ ^ r) j)
        (fun r hr => (pathPos_pow (by have := Finset.mem_range.mp hr; omega)).1)
        (fun r₁ hr₁ r₂ hr₂ heq => pow_inj_lt_cycLen
          (by have := Finset.mem_range.mp hr₁; omega)
          (by have := Finset.mem_range.mp hr₂; omega) heq)
        (fun x hx => ⟨pathPos σ j x, Finset.mem_range.mpr (by have := pathPos_lt hx; omega), pow_pathPos hx⟩)
        (fun _ _ => rfl)
    rw [hP_bij]
    have hterm : ∀ r ∈ Finset.range (L + 1),
        √(V ((σ ^ r) j) (pEvenFn σ j ((σ ^ r) j))) * √(V ((σ ^ r) j) (pOddFn σ j ((σ ^ r) j))) =
        (if r < L then √(V ((σ ^ r) j) ((σ ^ (r + 1)) j)) else 1) *
        (if 0 < r then √(V ((σ ^ r) j) ((σ ^ (r - 1)) j)) else 1) := by
      intro r hr
      have hrL : r < cycLen σ j := by have := Finset.mem_range.mp hr; omega
      obtain ⟨hmem, hpos⟩ := pathPos_pow hrL
      have hσr : σ ((σ ^ r) j) = (σ ^ (r + 1)) j := by rw [pow_succ', Equiv.Perm.mul_apply]
      have hσir : 0 < r → σ⁻¹ ((σ ^ r) j) = (σ ^ (r - 1)) j := fun h0 => by
        apply σ.injective
        rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel h0]
      simp only [pEvenFn, pOddFn, hmem, ite_true, hpos]
      by_cases he : Even r
      · rw [ite_eq_left he, ite_eq_right (Nat.not_odd_iff_even.mpr he)]
        congr 1
        · by_cases hlt : r + 1 ≤ L
          · rw [ite_eq_left hlt, ite_eq_left (by omega : r < L), hσr]
          · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ r < L), hV_diag, Real.sqrt_one]
        · by_cases h0 : 0 < r
          · rw [ite_eq_left h0, ite_eq_left h0, hσir h0]
          · rw [ite_eq_right h0, ite_eq_right h0, hV_diag, Real.sqrt_one]
      · have ho : Odd r := Nat.not_even_iff_odd.mp he
        have h0 : 0 < r := by obtain ⟨k, hk⟩ := ho; omega
        rw [ite_eq_right he, ite_eq_left ho, mul_comm]
        congr 1
        · by_cases hlt : r + 1 ≤ L
          · rw [ite_eq_left hlt, ite_eq_left (by omega : r < L), hσr]
          · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ r < L), hV_diag, Real.sqrt_one]
        · rw [ite_eq_left h0, hσir h0]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hf1 : (∏ r ∈ Finset.range (L + 1), if r < L then √(V ((σ ^ r) j) ((σ ^ (r + 1)) j)) else 1) =
        ∏ r ∈ Finset.range L, √(V ((σ ^ r) j) ((σ ^ (r + 1)) j)) := by
      rw [Finset.prod_range_succ, ite_eq_right (lt_irrefl L), mul_one]
      exact Finset.prod_congr rfl fun r hr => ite_eq_left (Finset.mem_range.mp hr)
    have hf2 : (∏ r ∈ Finset.range (L + 1), if 0 < r then √(V ((σ ^ r) j) ((σ ^ (r - 1)) j)) else 1) =
        ∏ r ∈ Finset.range L, √(V ((σ ^ r) j) ((σ ^ (r + 1)) j)) := by
      rw [Finset.prod_range_succ', ite_eq_right (lt_irrefl 0), mul_one]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [ite_eq_left (Nat.succ_pos r), Nat.add_sub_cancel, hV_sym.apply]
    rw [hf1, hf2, ← Finset.prod_mul_distrib]
    have hsq : (∏ r ∈ Finset.range L, √(V ((σ ^ r) j) ((σ ^ (r + 1)) j)) * √(V ((σ ^ r) j) ((σ ^ (r + 1)) j))) =
        ∏ r ∈ Finset.range L, V ((σ ^ r) j) (σ ((σ ^ r) j)) :=
      Finset.prod_congr rfl fun r _ => by rw [Real.mul_self_sqrt (hV_nn _ _), pow_succ', Equiv.Perm.mul_apply]
    rw [hsq]
    refine Finset.prod_bij (fun r _ => (σ ^ r) j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; have hrlt := Finset.mem_range.mp hr
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, (pathPos_pow (by omega)).1⟩
      have := pow_inj_lt_cycLen (by omega) hL_lt (heq.trans hLend.symm); omega
    · intro r₁ hr₁ r₂ hr₂ heq
      exact pow_inj_lt_cycLen (by have := Finset.mem_range.mp hr₁; omega)
        (by have := Finset.mem_range.mp hr₂; omega) heq
    · intro x hx
      obtain ⟨hxi, hxP⟩ := Finset.mem_erase.mp hx
      have hrlt := pathPos_lt hxP; have hrx := pow_pathPos hxP
      have hrltL : pathPos σ j x < L := by
        by_contra hge; have heq : pathPos σ j x = L := by omega
        rw [heq, hLend] at hrx; exact hxi hrx.symm
      exact ⟨pathPos σ j x, Finset.mem_range.mpr hrltL, hrx⟩
  rw [hsplit_prod (fun x => √(V x (π₁ x))), hsplit_prod (fun x => √(V x (π₂ x))),
    hU1, hU2, hF1, hF2, mul_one, mul_one, mul_one, mul_one]
  have hcomb : (∏ x ∈ P, √(V x (π₁ x))) * (∏ x ∈ Sr, √(V x (π₁ x))) *
      ((∏ x ∈ P, √(V x (π₂ x))) * (∏ x ∈ Sr, √(V x (π₂ x)))) =
      (∏ x ∈ P.erase i, V x (σ x)) * (∏ x ∈ Sr, V x (σ x)) := by
    rw [← hP_prod, ← hSr_prod]; ring
  rw [hcomb]
  have hcore_eq : coreWeight V U (encC σ j) = ∏ x ∈ U, V x (σ x) :=
    Finset.prod_congr rfl fun x hx => by change V x (if x ∈ U then σ x else x) = _; rw [ite_eq_left hx]
  rw [hcore_eq]
  have hF_one : ∏ x ∈ F, V x (σ x) = 1 := Finset.prod_eq_one fun x hx => by
    have hn := Finset.mem_compl.mp hx; simp only [Finset.mem_union, not_or] at hn
    have hfix : σ x = x := by
      by_contra hne
      rcases Nat.even_or_odd (cycLen σ x) with hE | hO
      · exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1.1, hne, hE⟩)
      · have hne1 : cycLen σ x ≠ 1 := fun h => hne ((cycLen_eq_one_iff σ x).mp h)
        have hpos := cycLen_pos σ x
        exact hn.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1.1, by obtain ⟨k, hk⟩ := hO; omega, hO⟩)
    rw [hfix, hV_diag]
  have hiP : i ∈ P := hLend ▸ (pathPos_pow hL_lt).1
  have hsplit_er : ∏ k ∈ Finset.univ.erase i, V k (σ k) =
      (∏ x ∈ P.erase i, V x (σ x)) * (∏ x ∈ U, V x (σ x)) * (∏ x ∈ Sr, V x (σ x)) * (∏ x ∈ F, V x (σ x)) := by
    have hu : P.erase i ∪ U ∪ Sr ∪ F = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true, F]
      by_cases hxi : x = i
      · subst hxi; simp [hiP, Finset.disjoint_left.mp hdPU hiP, Finset.disjoint_left.mp hdPSr hiP]
      · simp [hxi]; tauto
    rw [← hu]
    have hd1 : Disjoint (P.erase i) U := hdPU.mono_left (Finset.erase_subset _ _)
    have hd2 : Disjoint (P.erase i ∪ U) Sr :=
      Finset.disjoint_union_left.mpr ⟨hdPSr.mono_left (Finset.erase_subset _ _), hdUSr⟩
    have hd3 : Disjoint (P.erase i ∪ U ∪ Sr) F :=
      disjoint_compl_right.mono_left (Finset.union_subset_union_left (Finset.union_subset_union_left (Finset.erase_subset _ _)))
    rw [Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
  rw [hsplit_er, hF_one, mul_one]; ring

private lemma combPerm_inj {i j : Fin n} (hij : i ≠ j)
    {σ₁ σ₂ : Perm (Fin n)} (hσ₁ : σ₁ i = j) (hσ₂ : σ₂ i = j) {f₁ f₂ : Bool}
    (hUeq : encU σ₁ j = encU σ₂ j) (hCeq : encC σ₁ j = encC σ₂ j)
    (hπ₁eq : combPerm1 σ₁ j f₁ = combPerm1 σ₂ j f₂)
    (hπ₂eq : combPerm2 σ₁ j f₁ = combPerm2 σ₂ j f₂) :
    σ₁ = σ₂ ∧ f₁ = f₂ := by
  have hfn1 : ∀ x, combFn1 σ₁ j f₁ x = combFn1 σ₂ j f₂ x := fun x =>
    congrFun (congrArg DFunLike.coe hπ₁eq) x
  have hfn2 : ∀ x, combFn2 σ₁ j f₁ x = combFn2 σ₂ j f₂ x := fun x =>
    congrFun (congrArg DFunLike.coe hπ₂eq) x
  obtain ⟨hL1₁, hLend₁⟩ := path_end hij hσ₁
  obtain ⟨hL1₂, hLend₂⟩ := path_end hij hσ₂
  have hj_pos₁ : pathPos σ₁ j j = 0 := (pathPos_pow (cycLen_pos σ₁ j)).2
  have hj_pos₂ : pathPos σ₂ j j = 0 := (pathPos_pow (cycLen_pos σ₂ j)).2
  have hj_ne₁ : σ₁ j ≠ j := fun h => hij (σ₁.injective (hσ₁.trans h.symm))
  have hj_ne₂ : σ₂ j ≠ j := fun h => hij (σ₂.injective (hσ₂.trans h.symm))
  have hpe_j₁ : pEvenFn σ₁ j j = σ₁ j := by simp [pEvenFn, mem_cycOrb_self, hj_pos₁, hL1₁]
  have hpo_j₁ : pOddFn σ₁ j j = j := by simp [pOddFn, mem_cycOrb_self, hj_pos₁]
  have hpe_j₂ : pEvenFn σ₂ j j = σ₂ j := by simp [pEvenFn, mem_cycOrb_self, hj_pos₂, hL1₂]
  have hpo_j₂ : pOddFn σ₂ j j = j := by simp [pOddFn, mem_cycOrb_self, hj_pos₂]
  have hflag_eq : f₁ = f₂ := by
    have hj := hfn1 j
    simp only [combFn1, mem_cycOrb_self, ite_true] at hj
    cases f₁ <;> cases f₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, hpe_j₁, hpo_j₂] at hj; exact absurd hj hj_ne₁
    · simp only [Bool.false_eq_true, ↓reduceIte, hpo_j₁, hpe_j₂] at hj; exact absurd hj.symm hj_ne₂
    · rfl
  subst hflag_eq
  have hpe_eq : ∀ x, x ∈ cycOrb σ₁ j → x ∈ cycOrb σ₂ j → pEvenFn σ₁ j x = pEvenFn σ₂ j x := by
    intro x hx1 hx2
    cases f₁
    · have h := hfn1 x; simpa [combFn1, hx1, hx2] using h
    · have h := hfn2 x; simpa [combFn2, hx1, hx2] using h
  have hpo_eq : ∀ x, x ∈ cycOrb σ₁ j → x ∈ cycOrb σ₂ j → pOddFn σ₁ j x = pOddFn σ₂ j x := by
    intro x hx1 hx2
    cases f₁
    · have h := hfn2 x; simpa [combFn2, hx1, hx2] using h
    · have h := hfn1 x; simpa [combFn1, hx1, hx2] using h
  have hwalk : ∀ r : ℕ, r ≤ cycLen σ₁ j - 1 → r ≤ cycLen σ₂ j - 1 → (σ₁ ^ r) j = (σ₂ ^ r) j := by
    intro r; induction r with
    | zero => intros; rfl
    | succ r ih =>
      intro hr1 hr2
      have hprev := ih (by omega) (by omega)
      set x := (σ₁ ^ r) j
      obtain ⟨hx1, hp1⟩ := pathPos_pow (σ := σ₁) (j := j) (r := r) (by omega)
      obtain ⟨hx2, hp2⟩ := pathPos_pow (σ := σ₂) (j := j) (r := r) (by omega)
      rw [← hprev] at hx2 hp2
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← hprev]
      rcases Nat.even_or_odd r with hE | hO
      · have h := hpe_eq x hx1 hx2
        dsimp only [pEvenFn] at h
        rw [ite_eq_left hx1, ite_eq_left hx2, hp1, hp2, ite_eq_left hE, ite_eq_left hE,
          ite_eq_left hr1, ite_eq_left hr2] at h
        exact h
      · have h := hpo_eq x hx1 hx2
        dsimp only [pOddFn] at h
        rw [ite_eq_left hx1, ite_eq_left hx2, hp1, hp2, ite_eq_left hO, ite_eq_left hO,
          ite_eq_left hr1, ite_eq_left hr2] at h
        exact h
  have hLeq : cycLen σ₁ j - 1 = cycLen σ₂ j - 1 := by
    have hpos1 := cycLen_pos σ₁ j; have hpos2 := cycLen_pos σ₂ j
    rcases lt_trichotomy (cycLen σ₁ j - 1) (cycLen σ₂ j - 1) with hlt | heqL | hgt
    · have h1 := hwalk (cycLen σ₁ j - 1) le_rfl hlt.le
      rw [hLend₁] at h1
      have := pow_inj_lt_cycLen (show cycLen σ₁ j - 1 < cycLen σ₂ j by omega)
        (show cycLen σ₂ j - 1 < cycLen σ₂ j by omega) (h1.symm.trans hLend₂.symm)
      omega
    · exact heqL
    · have h1 := hwalk (cycLen σ₂ j - 1) hgt.le le_rfl
      rw [hLend₂] at h1
      have := pow_inj_lt_cycLen (show cycLen σ₂ j - 1 < cycLen σ₁ j by omega)
        (show cycLen σ₁ j - 1 < cycLen σ₁ j by omega) (h1.trans hLend₁.symm)
      omega
  have hPeq : cycOrb σ₁ j = cycOrb σ₂ j := by
    ext x; constructor
    · intro hx; have hrlt := pathPos_lt hx; have hrx := pow_pathPos hx
      rw [← hrx, hwalk _ (by omega) (by omega)]
      exact (pathPos_pow (by omega)).1
    · intro hx; have hrlt := pathPos_lt hx; have hrx := pow_pathPos hx
      rw [← hrx, ← hwalk _ (by omega) (by omega)]
      exact (pathPos_pow (by omega)).1
  have hσ_on_P : ∀ x ∈ cycOrb σ₁ j, σ₁ x = σ₂ x := fun x hx => by
    have hrlt := pathPos_lt hx; have hrx := pow_pathPos hx
    by_cases hlast : pathPos σ₁ j x = cycLen σ₁ j - 1
    · have hxi : x = i := by rw [← hrx, hlast, hLend₁]
      rw [hxi, hσ₁, hσ₂]
    · have hlt1 : pathPos σ₁ j x + 1 ≤ cycLen σ₁ j - 1 := by omega
      have hprev := hwalk (pathPos σ₁ j x) (by omega) (by omega)
      have hnext := hwalk (pathPos σ₁ j x + 1) hlt1 (by omega)
      rw [← hrx, ← Equiv.Perm.mul_apply, ← pow_succ', hnext, pow_succ', Equiv.Perm.mul_apply, ← hprev]
  have hSreq : encSrest σ₁ j = encSrest σ₂ j := by
    ext x
    by_cases hxP : x ∈ cycOrb σ₁ j
    · simp [encSrest, hxP, hPeq ▸ hxP]
    · have hxP₂ : x ∉ cycOrb σ₂ j := hPeq ▸ hxP
      have h1 := hfn1 x; simp only [combFn1, hxP, hxP₂, ite_false] at h1
      have hne_of : ∀ σ : Perm (Fin n), x ∈ encSrest σ j ↔ evenToMatch1 (encSrest σ j) (encτ σ j) x ≠ x := by
        intro σ; by_cases hys : x ∈ encSrest σ j
        · simp only [evenToMatch1, hys, ite_true, true_iff]
          have hne := ((encCτ_valid σ j).2.2 x hys).1
          split_ifs
          · exact hne
          · exact fun h => hne (by have h' := congrArg (encτ σ j) h; rw [perm_apply_inv] at h'; exact h'.symm)
        · simp [evenToMatch1, hys]
      rw [hne_of σ₁, hne_of σ₂, h1]
  have hτeq : encτ σ₁ j = encτ σ₂ j := by
    have hm1_eq : ∀ x, evenToMatch1 (encSrest σ₁ j) (encτ σ₁ j) x =
        evenToMatch1 (encSrest σ₂ j) (encτ σ₂ j) x := fun x => by
      by_cases hxP : x ∈ cycOrb σ₁ j
      · have hx1 : x ∉ encSrest σ₁ j := fun h => (Finset.mem_filter.mp h).2.1 hxP
        simp [evenToMatch1, hx1, hSreq ▸ hx1]
      · have h := hfn1 x; simpa [combFn1, hxP, hPeq ▸ hxP] using h
    have hm2_eq : ∀ x, evenToMatch2 (encSrest σ₁ j) (encτ σ₁ j) x =
        evenToMatch2 (encSrest σ₂ j) (encτ σ₂ j) x := fun x => by
      by_cases hxP : x ∈ cycOrb σ₁ j
      · have hx1 : x ∉ encSrest σ₁ j := fun h => (Finset.mem_filter.mp h).2.1 hxP
        simp [evenToMatch2, hx1, hSreq ▸ hx1]
      · have h := hfn2 x; simpa [combFn2, hxP, hPeq ▸ hxP] using h
    let m1₁ : Perm (Fin n) := Equiv.ofBijective (evenToMatch1 (encSrest σ₁ j) (encτ σ₁ j))
      (Function.Involutive.bijective (evenToMatch_invol (encCτ_valid σ₁ j).2).1)
    let m2₁ : Perm (Fin n) := Equiv.ofBijective (evenToMatch2 (encSrest σ₁ j) (encτ σ₁ j))
      (Function.Involutive.bijective (evenToMatch_invol (encCτ_valid σ₁ j).2).2)
    let m1₂ : Perm (Fin n) := Equiv.ofBijective (evenToMatch1 (encSrest σ₂ j) (encτ σ₂ j))
      (Function.Involutive.bijective (evenToMatch_invol (encCτ_valid σ₂ j).2).1)
    let m2₂ : Perm (Fin n) := Equiv.ofBijective (evenToMatch2 (encSrest σ₂ j) (encτ σ₂ j))
      (Function.Involutive.bijective (evenToMatch_invol (encCτ_valid σ₂ j).2).2)
    have hm1p : m1₁ = m1₂ := Equiv.ext hm1_eq
    have hm2p : m2₁ = m2₂ := Equiv.ext hm2_eq
    exact Equiv.ext fun x => by
      rw [evenToMatch_reconst σ₁ j x, evenToMatch_reconst σ₂ j x]
      have hgen : ∀ (S₁ S₂ : Finset (Fin n)) (a₁ a₂ b₁ b₂ : Perm (Fin n)),
          S₁ = S₂ → a₁ = a₂ → b₁ = b₂ → pairToEven S₁ a₁ b₁ x = pairToEven S₂ a₂ b₂ x := by
        rintro _ _ _ _ _ _ rfl rfl rfl; rfl
      exact hgen _ _ _ _ _ _ hSreq hm1p hm2p
  refine ⟨Equiv.ext fun x => ?_, rfl⟩
  by_cases hxP : x ∈ cycOrb σ₁ j
  · exact hσ_on_P x hxP
  · by_cases hxU : x ∈ encU σ₁ j
    · have h := congrFun (congrArg DFunLike.coe hCeq) x
      change (if x ∈ encU σ₁ j then σ₁ x else x) = (if x ∈ encU σ₂ j then σ₂ x else x) at h
      simpa [hxU, hUeq ▸ hxU] using h
    · by_cases hxSr : x ∈ encSrest σ₁ j
      · have h := congrFun (congrArg DFunLike.coe hτeq) x
        change (if x ∈ encSrest σ₁ j then σ₁ x else x) = (if x ∈ encSrest σ₂ j then σ₂ x else x) at h
        simpa [hxSr, hSreq ▸ hxSr] using h
      · have hfix : ∀ σ : Perm (Fin n), x ∉ cycOrb σ j → x ∉ encU σ j → x ∉ encSrest σ j → σ x = x := by
          intro σ h1 h2 h3; by_contra hne
          rcases Nat.even_or_odd (cycLen σ x) with hE | hO
          · exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hne, hE⟩)
          · have hne1 : cycLen σ x ≠ 1 := fun h => hne ((cycLen_eq_one_iff σ x).mp h)
            have hpos := cycLen_pos σ x
            exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by obtain ⟨k, hk⟩ := hO; omega, hO⟩)
        rw [hfix σ₁ hxP hxU hxSr, hfix σ₂ (hPeq ▸ hxP) (hUeq ▸ hxU) (hSreq ▸ hxSr)]

private lemma inner_prod_ge_two_minor {V : Matrix (Fin n) (Fin n) ℝ}
    (hV_sym : V.IsSymm) (hV_diag : ∀ k, V k k = 1) (hV_nn : ∀ a c, 0 ≤ V a c)
    {i j : Fin n} (hij : i ≠ j) :
    2 * (∑ σ : Perm (Fin n) with σ i = j, ∏ k ∈ Finset.univ.erase i, V k (σ k)) ≤
      ∑ U : Finset (Fin n) with i ∉ U ∧ j ∉ U,
        ∑ C : Perm (Fin n) with IsOddCore U C,
          coreWeight V U C * ∑ S ∈ Uᶜ.powerset,
            matchSum V (symmDiff S {i}) * matchSum V (symmDiff S {j}) := by
  let Tup := Finset (Fin n) × Perm (Fin n) × Finset (Fin n) × Perm (Fin n) × Perm (Fin n)
  let Q : Finset Tup := Finset.univ.filter fun q =>
    (i ∉ q.1 ∧ j ∉ q.1) ∧ IsOddCore q.1 q.2.1 ∧ q.2.2.1 ⊆ q.1ᶜ ∧
      IsMatch (symmDiff q.2.2.1 {i}) q.2.2.2.1 ∧ IsMatch (symmDiff q.2.2.1 {j}) q.2.2.2.2
  have hRHS :
      (∑ U : Finset (Fin n) with i ∉ U ∧ j ∉ U,
        ∑ C : Perm (Fin n) with IsOddCore U C,
          coreWeight V U C * ∑ S ∈ Uᶜ.powerset,
            matchSum V (symmDiff S {i}) * matchSum V (symmDiff S {j})) =
      ∑ q ∈ Q, coreWeight V q.1 q.2.1 *
        (matchWeight V (symmDiff q.2.2.1 {i}) q.2.2.2.1 *
          matchWeight V (symmDiff q.2.2.1 {j}) q.2.2.2.2) := by
    have hexp :
        (∑ U : Finset (Fin n) with i ∉ U ∧ j ∉ U,
          ∑ C : Perm (Fin n) with IsOddCore U C,
            coreWeight V U C * ∑ S ∈ Uᶜ.powerset,
              matchSum V (symmDiff S {i}) * matchSum V (symmDiff S {j})) =
        ∑ U : Finset (Fin n) with i ∉ U ∧ j ∉ U,
          ∑ C : Perm (Fin n) with IsOddCore U C,
            ∑ S ∈ Uᶜ.powerset,
              ∑ π₁ : Perm (Fin n) with IsMatch (symmDiff S {i}) π₁,
                ∑ π₂ : Perm (Fin n) with IsMatch (symmDiff S {j}) π₂,
                  coreWeight V U C * (matchWeight V (symmDiff S {i}) π₁ *
                    matchWeight V (symmDiff S {j}) π₂) := by
      refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [matchSum, matchSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hexp]
    simp only [Q, Finset.sum_filter]
    symm
    calc ∑ x : Tup,
            (if (i ∉ x.1 ∧ j ∉ x.1) ∧ IsOddCore x.1 x.2.1 ∧ x.2.2.1 ⊆ x.1ᶜ ∧
                IsMatch (symmDiff x.2.2.1 {i}) x.2.2.2.1 ∧ IsMatch (symmDiff x.2.2.1 {j}) x.2.2.2.2
             then coreWeight V x.1 x.2.1 *
               (matchWeight V (symmDiff x.2.2.1 {i}) x.2.2.2.1 *
                 matchWeight V (symmDiff x.2.2.1 {j}) x.2.2.2.2) else 0)
        = ∑ U : Finset (Fin n), ∑ C : Perm (Fin n), ∑ S : Finset (Fin n),
            ∑ π₁ : Perm (Fin n), ∑ π₂ : Perm (Fin n),
              (if (i ∉ U ∧ j ∉ U) ∧ IsOddCore U C ∧ S ⊆ Uᶜ ∧
                  IsMatch (symmDiff S {i}) π₁ ∧ IsMatch (symmDiff S {j}) π₂
               then coreWeight V U C *
                 (matchWeight V (symmDiff S {i}) π₁ * matchWeight V (symmDiff S {j}) π₂) else 0) := by
          simp only [Tup, Fintype.sum_prod_type]
      _ = _ := by
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hU : i ∉ U ∧ j ∉ U
          · simp only [hU.1, hU.2, not_false_eq_true, true_and, ite_true]
            refine Finset.sum_congr rfl fun C _ => ?_
            by_cases hC : IsOddCore U C
            · simp only [hC, true_and, ite_true]
              rw [sum_powerset_filter]
              refine Finset.sum_congr rfl fun S _ => ?_
              by_cases hS : S ⊆ Uᶜ
              · simp only [hS, true_and, ite_true]
                refine Finset.sum_congr rfl fun π₁ _ => ?_
                by_cases h1 : IsMatch (symmDiff S {i}) π₁
                · simp only [h1, true_and, ite_true]
                · simp [h1]
              · simp [hS]
            · simp [hC]
          · simp [hU]
  rw [hRHS]
  let Dom := Finset.univ.filter fun p : Perm (Fin n) × Bool => p.1 i = j
  have hLHS : 2 * (∑ σ : Perm (Fin n) with σ i = j, ∏ k ∈ Finset.univ.erase i, V k (σ k)) =
      ∑ p ∈ Dom, ∏ k ∈ Finset.univ.erase i, V k (p.1 k) := by
    simp only [Dom, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [Finset.sum_add_distrib, two_mul]
  rw [hLHS]
  let enc : Perm (Fin n) × Bool → Tup := fun p =>
    let π₁ := combPerm1 p.1 j p.2
    let π₂ := combPerm2 p.1 j p.2
    let S₁ := Finset.univ.filter fun x => π₁ x ≠ x
    (encU p.1 j, encC p.1 j, symmDiff S₁ {i}, π₁, π₂)
  have henc_mem : ∀ p ∈ Dom, enc p ∈ Q := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, combPerm_valid hij (Finset.mem_filter.mp hp).2 p.2⟩
  have henc_wt : ∀ p ∈ Dom,
      coreWeight V (enc p).1 (enc p).2.1 *
        (matchWeight V (symmDiff (enc p).2.2.1 {i}) (enc p).2.2.2.1 *
          matchWeight V (symmDiff (enc p).2.2.1 {j}) (enc p).2.2.2.2) =
      ∏ k ∈ Finset.univ.erase i, V k (p.1 k) := fun p hp =>
    combPerm_weight hV_sym hV_diag hV_nn hij (Finset.mem_filter.mp hp).2 p.2
  have henc_inj : ∀ p₁ ∈ Dom, ∀ p₂ ∈ Dom, enc p₁ = enc p₂ → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq => by
    have h1 := combPerm_inj hij (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
      (congrArg Prod.fst heq) (congrArg (fun q => q.2.1) heq)
      (congrArg (fun q => q.2.2.2.1) heq) (congrArg (fun q => q.2.2.2.2) heq)
    exact Prod.ext h1.1 h1.2
  calc ∑ p ∈ Dom, ∏ k ∈ Finset.univ.erase i, V k (p.1 k)
      = ∑ p ∈ Dom, coreWeight V (enc p).1 (enc p).2.1 *
          (matchWeight V (symmDiff (enc p).2.2.1 {i}) (enc p).2.2.2.1 *
            matchWeight V (symmDiff (enc p).2.2.1 {j}) (enc p).2.2.2.2) :=
        Finset.sum_congr rfl fun p hp => (henc_wt p hp).symm
    _ = ∑ q ∈ Dom.image enc, coreWeight V q.1 q.2.1 *
          (matchWeight V (symmDiff q.2.2.1 {i}) q.2.2.2.1 *
            matchWeight V (symmDiff q.2.2.1 {j}) q.2.2.2.2) :=
        (Finset.sum_image (f := fun q : Tup => coreWeight V q.1 q.2.1 *
          (matchWeight V (symmDiff q.2.2.1 {i}) q.2.2.2.1 *
            matchWeight V (symmDiff q.2.2.1 {j}) q.2.2.2.2)) henc_inj).symm
    _ ≤ ∑ q ∈ Q, coreWeight V q.1 q.2.1 *
          (matchWeight V (symmDiff q.2.2.1 {i}) q.2.2.2.1 *
            matchWeight V (symmDiff q.2.2.1 {j}) q.2.2.2.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr henc_mem)
          (fun q _ _ => mul_nonneg (coreWeight_nonneg hV_nn _ _)
            (mul_nonneg (matchWeight_nonneg _ _ _) (matchWeight_nonneg _ _ _)))

/-- Main combinatorial bound: for symmetric nonnegative `V` with unit diagonal and `i ≠ j`,
    `2 * ∑_{σ : σ i = j} ∏_{k ≠ i} V k (σ k) ≤ V.permanent`. -/
theorem two_minor_le_perm {V : Matrix (Fin n) (Fin n) ℝ}
    (hV_sym : V.IsSymm) (hV_diag : ∀ k, V k k = 1) (hV_nn : ∀ a c, 0 ≤ V a c)
    {i j : Fin n} (hij : i ≠ j) :
    2 * (∑ σ : Perm (Fin n) with σ i = j, ∏ k ∈ Finset.univ.erase i, V k (σ k)) ≤ V.permanent := by
  let Idx := Finset (Fin n) × Perm (Fin n) × Finset (Fin n)
  let v (k : Fin n) (x : Idx) : ℝ :=
    if k ∉ x.1 ∧ IsOddCore x.1 x.2.1 ∧ x.2.2 ⊆ x.1ᶜ then
      √(coreWeight V x.1 x.2.1) * matchSum V (symmDiff x.2.2 {k})
    else 0
  have hv_nn : ∀ k x, 0 ≤ v k x := fun k x => by
    dsimp only [v]; split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (matchSum_nonneg _ _)
    · exact le_rfl
  have hv_norm : ∀ k : Fin n, ∑ x : Idx, (v k x) ^ 2 ≤ V.permanent := fun k => by
    have heq : ∑ x : Idx, (v k x) ^ 2 =
        ∑ U : Finset (Fin n) with k ∉ U,
          ∑ C : Perm (Fin n) with IsOddCore U C,
            coreWeight V U C * ∑ S ∈ Uᶜ.powerset, (matchSum V (symmDiff S {k})) ^ 2 := by
      simp only [Idx, Fintype.sum_prod_type, v]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hkU : k ∉ U
      · simp only [hkU, not_false_eq_true, true_and, ite_true, Finset.sum_filter]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases hC : IsOddCore U C
        · simp only [hC, true_and, ite_true, Finset.mul_sum, sum_powerset_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : S ⊆ Uᶜ
          · simp only [hS, ite_true, mul_pow, Real.sq_sqrt (coreWeight_nonneg hV_nn U C)]
          · simp [hS]
        · simp [hC]
      · simp [hkU]
    rw [heq]; exact norm_sq_le_perm hV_sym hV_diag hV_nn k
  have hdot_eq : ∑ x : Idx, v i x * v j x =
      ∑ U : Finset (Fin n) with i ∉ U ∧ j ∉ U,
        ∑ C : Perm (Fin n) with IsOddCore U C,
          coreWeight V U C * ∑ S ∈ Uᶜ.powerset,
            matchSum V (symmDiff S {i}) * matchSum V (symmDiff S {j}) := by
    simp only [Idx, Fintype.sum_prod_type, v]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : i ∉ U ∧ j ∉ U
    · simp only [hU.1, hU.2, not_false_eq_true, true_and, ite_true, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hC : IsOddCore U C
      · simp only [hC, true_and, ite_true, Finset.mul_sum, sum_powerset_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S ⊆ Uᶜ
        · simp only [hS, ite_true]
          have hsq := Real.mul_self_sqrt (coreWeight_nonneg hV_nn U C)
          calc √(coreWeight V U C) * matchSum V (symmDiff S {i}) *
                (√(coreWeight V U C) * matchSum V (symmDiff S {j}))
              = (√(coreWeight V U C) * √(coreWeight V U C)) *
                (matchSum V (symmDiff S {i}) * matchSum V (symmDiff S {j})) := by ring
            _ = coreWeight V U C * (matchSum V (symmDiff S {i}) * matchSum V (symmDiff S {j})) := by rw [hsq]
        · simp [hS]
      · simp [hC]
    · simp only [hU, ite_false]
      rw [not_and_or] at hU
      refine Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun S _ => ?_
      rcases hU with hi | hj
      · simp [hi]
      · simp [hj]
  have hcs : (∑ x : Idx, v i x * v j x) ^ 2 ≤ (∑ x : Idx, (v i x) ^ 2) * (∑ x : Idx, (v j x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i) (v j)
  have hdot_nn : 0 ≤ ∑ x : Idx, v i x * v j x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hv_nn i x) (hv_nn j x)
  have hperm_nn : 0 ≤ V.permanent := by
    rw [perm_rows]; exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun k _ => hV_nn k (σ k)
  have hdot_le : ∑ x : Idx, v i x * v j x ≤ V.permanent := by
    have h1 : (∑ x : Idx, v i x * v j x) ^ 2 ≤ V.permanent * V.permanent :=
      hcs.trans (mul_le_mul (hv_norm i) (hv_norm j)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hperm_nn)
    nlinarith
  exact (inner_prod_ge_two_minor hV_sym hV_diag hV_nn hij).trans (hdot_eq ▸ hdot_le)

end CyclesAndMatchings

section GibbsEdgeConstraints

variable {b : ℕ}

/-- Moving probability at row `i` under `Reveal.gibbs (1 + M)`. -/
def moveProb (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i : Fin (b + 2)) : ℝ :=
  1 - Reveal.home (Reveal.gibbs (1 + M)) i

/-- Arrow probability `P(σ i = j)` under `Reveal.gibbs (1 + M)`. -/
def arrowProb (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i j : Fin (b + 2)) : ℝ :=
  ∑ σ : Perm (Fin (b + 2)) with σ i = j, Reveal.gibbs (1 + M) σ

/-- Double-fix probability `P(σ i = i ∧ σ j = j)`. -/
def doubleFixProb (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i j : Fin (b + 2)) : ℝ :=
  ∑ σ : Perm (Fin (b + 2)) with σ i = i ∧ σ j = j, Reveal.gibbs (1 + M) σ

/-- Double-arrow probability `P(σ i = j ∧ σ j = i)`. -/
def doubleArrowProb (M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ) (i j : Fin (b + 2)) : ℝ :=
  ∑ σ : Perm (Fin (b + 2)) with σ i = j ∧ σ j = i, Reveal.gibbs (1 + M) σ

lemma one_add_perm_pos_of_nn {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) : 0 < (1 + M).permanent := by
  have h1 : (1 : ℝ) ≤ (1 + M).permanent := by
    rw [perm_rows]
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin (b + 2)))),
        0 ≤ ∏ a, (1 + M) a (σ a) := fun σ _ =>
      Finset.prod_nonneg fun a _ => by
        rw [Matrix.add_apply, Matrix.one_apply]; split_ifs <;> linarith [hnn a (σ a)]
    have hid : (1 : ℝ) ≤ ∏ a : Fin (b + 2), (1 + M) a ((1 : Perm (Fin (b + 2))) a) := by
      have hsub : ∀ s : Finset (Fin (b + 2)), (1 : ℝ) ≤ ∏ a ∈ s, (1 + M) a ((1 : Perm (Fin (b + 2))) a) :=
        fun s => Finset.induction_on s (by simp) fun a s ha ih => by
          rw [Finset.prod_insert ha]
          have : (1 : ℝ) ≤ (1 + M) a ((1 : Perm (Fin (b + 2))) a) := by simp [Matrix.add_apply, hnn a a]
          nlinarith
      exact hsub Finset.univ
    exact hid.trans (Finset.single_le_sum hterm (Finset.mem_univ (1 : Perm (Fin (b + 2)))))
  linarith

lemma one_add_entries_nn {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (i j : Fin (b + 2)) : 0 ≤ (1 + M) i j := by
  rw [Matrix.add_apply, Matrix.one_apply]; split_ifs <;> linarith [hnn i j]

lemma gibbs_inv_eq {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ} (hsym : M.IsSymm)
    (σ : Perm (Fin (b + 2))) : Reveal.gibbs (1 + M) σ⁻¹ = Reveal.gibbs (1 + M) σ := by
  unfold Reveal.gibbs
  congr 1
  refine Finset.prod_bij (fun k _ => σ⁻¹ k) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => σ⁻¹.injective h)
    (fun y _ => ⟨σ y, Finset.mem_univ _, by simp⟩) (fun k _ => ?_)
  simp only [perm_apply_inv, Matrix.add_apply, Matrix.one_apply, hsym.apply]
  by_cases h : k = σ⁻¹ k
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma arrowProb_symm {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ} (hsym : M.IsSymm)
    (i j : Fin (b + 2)) : arrowProb M i j = arrowProb M j i := by
  unfold arrowProb
  refine Finset.sum_bij (fun σ _ => σ⁻¹) ?_ (fun _ _ _ _ h => inv_injective h) ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, by apply σ.injective; simpa using hσ.2.symm⟩
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    refine ⟨τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      apply τ.injective; simpa using hτ.2.symm⟩, inv_inv τ⟩
  · intro σ _; exact (gibbs_inv_eq hsym σ).symm

lemma arrowProb_le_half_weight {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0) (hnn : ∀ a c, 0 ≤ M a c)
    {i j : Fin (b + 2)} (hij : i ≠ j) :
    arrowProb M i j ≤ M i j / 2 := by
  have hZ := one_add_perm_pos_of_nn hnn
  have hV_sym : (1 + M).IsSymm := by
    apply Matrix.IsSymm.ext; intro a c
    simp only [Matrix.add_apply, Matrix.one_apply, hsym.apply, eq_comm (a := c)]
  have hV_diag : ∀ k, (1 + M) k k = 1 := fun k => by simp [Matrix.add_apply, hdiag k]
  have hminor := two_minor_le_perm hV_sym hV_diag (one_add_entries_nn hnn) hij
  have hnum : arrowProb M i j =
      M i j * (∑ σ : Perm (Fin (b + 2)) with σ i = j,
        ∏ k ∈ Finset.univ.erase i, (1 + M) k (σ k)) / (1 + M).permanent := by
    unfold arrowProb Reveal.gibbs
    rw [← Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hσi : σ i = j := (Finset.mem_filter.mp hσ).2
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hσi]
    simp [Matrix.add_apply, Matrix.one_apply, hij]
  rw [hnum, div_le_div_iff₀ hZ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [hnn i j, hminor]

lemma doubleArrow_eq_sq_doubleFix {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0) {i j : Fin (b + 2)} (hij : i ≠ j) :
    doubleArrowProb M i j = M i j ^ 2 * doubleFixProb M i j := by
  unfold doubleArrowProb doubleFixProb Reveal.gibbs
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun σ _ => Equiv.swap i j * σ) ?_
    (fun _ _ _ _ h => mul_left_cancel h) ?_ ?_
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, h1],
      by simp [Equiv.Perm.mul_apply, h2]⟩
  · intro τ hτ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hτ).2
    refine ⟨Equiv.swap i j * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [Equiv.Perm.mul_apply, h1], by simp [Equiv.Perm.mul_apply, h2]⟩,
      by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    rw [← mul_div_assoc]
    congr 1
    have hsplit : ∀ f : Fin (b + 2) → ℝ,
        ∏ k : Fin (b + 2), f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := fun f => by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    rw [hsplit (fun k => (1 + M) k (σ k)),
      hsplit (fun k => (1 + M) k ((Equiv.swap i j * σ) k))]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (1 + M) k (σ k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, (1 + M) k ((Equiv.swap i j * σ) k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hσki : σ k ≠ i := fun h => hkj (σ.injective (h.trans h2.symm))
      have hσkj : σ k ≠ j := fun h => hki (σ.injective (h.trans h1.symm))
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσki hσkj]
    rw [hrest]
    simp only [Equiv.Perm.mul_apply, h1, h2, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Matrix.add_apply, Matrix.one_apply, hij, hij.symm, hdiag, ite_true, ite_false,
      zero_add, add_zero, hsym.apply j i]
    ring

lemma doubleFix_eq_face_div {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hdiag : ∀ k, M k k = 0) (i : Fin (b + 2)) (j : Fin (b + 1)) :
    doubleFixProb M i (i.succAbove j) =
      (1 + face (face M i) j).permanent / (1 + M).permanent := by
  unfold doubleFixProb Reveal.gibbs
  rw [← Finset.sum_div, perm_rows (1 + face (face M i) j)]
  congr 1
  let e : Perm (Fin b) → Perm (Fin (b + 2)) := fun τ =>
    Reveal.extendAway i (Reveal.extendAway j τ)
  symm
  refine Finset.sum_bij (fun τ _ => e τ) ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reveal.extend_home i _,
      by rw [Reveal.extend_off, Reveal.extend_home]⟩
  · intro τ₁ _ τ₂ _ h; exact Reveal.extend_inj j (Reveal.extend_inj i h)
  · intro σ hσ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
    obtain ⟨ρ, hρ⟩ := Reveal.extend_surj i σ h1
    have hρj : ρ j = j := by
      have := congrArg (fun p : Perm (Fin (b + 2)) => p (i.succAbove j)) hρ
      rw [Reveal.extend_off, h2] at this
      exact Fin.succAbove_right_injective this
    obtain ⟨τ, hτ⟩ := Reveal.extend_surj j ρ hρj
    exact ⟨τ, Finset.mem_univ _, by simp [e, hτ, hρ]⟩
  · intro τ _
    rw [Fin.prod_univ_succAbove _ i, Reveal.extend_home,
      show (1 + M) i i = 1 from by simp [Matrix.add_apply, hdiag i], one_mul]
    rw [Fin.prod_univ_succAbove _ j, Reveal.extend_off, Reveal.extend_home,
      show (1 + M) (i.succAbove j) (i.succAbove j) = 1 from by simp [Matrix.add_apply, hdiag _],
      one_mul]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Reveal.extend_off, Reveal.extend_off]
    simp only [Matrix.add_apply, Matrix.one_apply, face, Matrix.submatrix_apply]
    congr 1
    by_cases h : k = τ k
    · rw [ite_eq_left h, ite_eq_left (congrArg (fun a => i.succAbove (j.succAbove a)) h)]
    · have hne : i.succAbove (j.succAbove k) ≠ i.succAbove (j.succAbove (τ k)) := fun e =>
        h (Fin.succAbove_right_injective (Fin.succAbove_right_injective e))
      rw [ite_eq_right h, ite_eq_right hne]

/-- Complete suite of edge probability constraints from `Critical M` for any positive edge `M i j > 0`. -/
theorem edge_probs_constraints {M : Matrix (Fin (b + 2)) (Fin (b + 2)) ℝ}
    (hsym : M.IsSymm) (hdiag : ∀ k, M k k = 0)
    (hnn : ∀ a c, 0 ≤ M a c) (hcap : ∀ a c, M a c ≤ 1) (hcrit : Critical M)
    {i j : Fin (b + 2)} (hpos : 0 < M i j) :
    let p := moveProb M i
    let q := moveProb M j
    let h := arrowProb M i j
    let δ := doubleFixProb M i j
    let z := doubleArrowProb M i j
    let X := h - z
    let B₀ := 1 - p - δ
    let A₀ := 1 - q - δ
    let Y₀ := p + q - 1 + δ - 2 * h + z
    (0 < p ∧ p < 1) ∧ (0 < q ∧ q < 1) ∧
    (0 < h ∧ h ≤ M i j / 2) ∧
    (0 ≤ z ∧ z ≤ δ ∧ z ≤ h ∧ z ≤ 1 / 3) ∧
    (0 ≤ X ∧ 0 ≤ B₀ ∧ 0 ≤ A₀ ∧ 0 ≤ Y₀) ∧
    (min (2 * h) (1 / 3) ≤ p + q - 2 * h) ∧
    (2 * h ≤ 1 + p - q ∧ 2 * h - p ≤ z) := by
  have hij : i ≠ j := fun e => by subst e; linarith [hdiag i]
  have hZ := one_add_perm_pos_of_nn hnn
  have hlaw := Reveal.gibbs_law (one_add_entries_nn hnn) hZ
  let μ := Reveal.gibbs (1 + M)
  have hμ_nn : ∀ σ, 0 ≤ μ σ := hlaw.nonneg
  have hμ_tot : ∑ σ, μ σ = 1 := hlaw.total
  let cδ := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i = i ∧ σ j = j
  let cB := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i = i ∧ σ j ≠ j
  let cA := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i ≠ i ∧ σ j = j
  let cz := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i = j ∧ σ j = i
  let cX1 := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i = j ∧ σ j ≠ i
  let cX2 := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i ≠ j ∧ σ j = i
  let cY := Finset.univ.filter fun σ : Perm (Fin (b + 2)) => σ i ≠ i ∧ σ i ≠ j ∧ σ j ≠ j ∧ σ j ≠ i
  have hB_eq : 1 - moveProb M i - doubleFixProb M i j = ∑ σ ∈ cB, μ σ := by
    have h1 : Reveal.home μ i = ∑ σ ∈ cδ, μ σ + ∑ σ ∈ cB, μ σ := by
      unfold Reveal.home; rw [← Finset.sum_union]
      · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, cδ, cB]; tauto
      · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
    unfold moveProb doubleFixProb; linarith
  have hA_eq : 1 - moveProb M j - doubleFixProb M i j = ∑ σ ∈ cA, μ σ := by
    have h1 : Reveal.home μ j = ∑ σ ∈ cδ, μ σ + ∑ σ ∈ cA, μ σ := by
      unfold Reveal.home; rw [← Finset.sum_union]
      · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, cδ, cA]; tauto
      · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.1 h1.1
    unfold moveProb doubleFixProb; linarith
  have hX1_eq : arrowProb M i j - doubleArrowProb M i j = ∑ σ ∈ cX1, μ σ := by
    have h1 : arrowProb M i j = ∑ σ ∈ cz, μ σ + ∑ σ ∈ cX1, μ σ := by
      unfold arrowProb; rw [← Finset.sum_union]
      · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, cz, cX1]; tauto
      · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.2 h1.2
    unfold doubleArrowProb; linarith
  have hX2_eq : arrowProb M i j - doubleArrowProb M i j = ∑ σ ∈ cX2, μ σ := by
    rw [arrowProb_symm hsym i j]
    have h1 : arrowProb M j i = ∑ σ ∈ cz, μ σ + ∑ σ ∈ cX2, μ σ := by
      unfold arrowProb; rw [← Finset.sum_union]
      · congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, cz, cX2]; tauto
      · rw [Finset.disjoint_filter]; intro σ _ h1 h2; exact h2.1 h1.1
    unfold doubleArrowProb; linarith
  have hsum7 : (∑ σ ∈ cδ, μ σ) + (∑ σ ∈ cB, μ σ) + (∑ σ ∈ cA, μ σ) +
      (∑ σ ∈ cz, μ σ) + (∑ σ ∈ cX1, μ σ) + (∑ σ ∈ cX2, μ σ) + (∑ σ ∈ cY, μ σ) = 1 := by
    rw [← hμ_tot]
    simp only [cδ, cB, cA, cz, cX1, cX2, cY, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h1 : σ i = i
    · have h2i : σ j ≠ i := fun h => hij (σ.injective (h1.trans h.symm))
      by_cases h2 : σ j = j <;> simp [h1, h2, h2i, hij, hij.symm]
    · by_cases h1j : σ i = j
      · have h2j : σ j ≠ j := fun h => hij (σ.injective (h1j.trans h.symm))
        by_cases h2i : σ j = i <;> simp [h1j, h2j, h2i, hij, hij.symm]
      · by_cases h2j : σ j = j
        · simp [h1, h1j, h2j, hij.symm]
        · by_cases h2i : σ j = i <;> simp [h1, h1j, h2j, h2i, hij]
  have hY_eq : moveProb M i + moveProb M j - 1 + doubleFixProb M i j -
      2 * arrowProb M i j + doubleArrowProb M i j = ∑ σ ∈ cY, μ σ := by
    have hδ_eq : doubleFixProb M i j = ∑ σ ∈ cδ, μ σ := rfl
    have hz_eq : doubleArrowProb M i j = ∑ σ ∈ cz, μ σ := rfl
    linarith [hB_eq, hA_eq, hX1_eq, hX2_eq, hsum7, hδ_eq, hz_eq]
  have hX_nn : 0 ≤ arrowProb M i j - doubleArrowProb M i j :=
    hX1_eq ▸ Finset.sum_nonneg fun σ _ => hμ_nn σ
  have hB_nn : 0 ≤ 1 - moveProb M i - doubleFixProb M i j :=
    hB_eq ▸ Finset.sum_nonneg fun σ _ => hμ_nn σ
  have hA_nn : 0 ≤ 1 - moveProb M j - doubleFixProb M i j :=
    hA_eq ▸ Finset.sum_nonneg fun σ _ => hμ_nn σ
  have hY_nn : 0 ≤ moveProb M i + moveProb M j - 1 + doubleFixProb M i j -
      2 * arrowProb M i j + doubleArrowProb M i j :=
    hY_eq ▸ Finset.sum_nonneg fun σ _ => hμ_nn σ
  have hμ_id_pos : 0 < μ 1 := by
    unfold μ Reveal.gibbs
    exact div_pos (Finset.prod_pos fun k _ => by simp [Matrix.add_apply, hdiag k]) hZ
  have hμ_swap_pos : 0 < μ (Equiv.swap i j) := by
    unfold μ Reveal.gibbs
    refine div_pos (Finset.prod_pos fun k _ => ?_) hZ
    by_cases hki : k = i
    · rw [hki]; simp [Matrix.add_apply, hij, hpos]
    · by_cases hkj : k = j
      · rw [hkj, Equiv.swap_apply_right, Matrix.add_apply, Matrix.one_apply_ne hij.symm, zero_add,
          ← hsym.apply j i]
        exact hpos
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Matrix.add_apply, hdiag k]
  have hh_pos : 0 < arrowProb M i j :=
    lt_of_lt_of_le hμ_swap_pos (Finset.single_le_sum (fun σ _ => hμ_nn σ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.swap_apply_left i j⟩))
  have hp_lt : moveProb M i < 1 := by
    unfold moveProb
    have : 0 < Reveal.home μ i := lt_of_lt_of_le hμ_id_pos
      (Finset.single_le_sum (fun σ _ => hμ_nn σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    linarith
  have hq_lt : moveProb M j < 1 := by
    unfold moveProb
    have : 0 < Reveal.home μ j := lt_of_lt_of_le hμ_id_pos
      (Finset.single_le_sum (fun σ _ => hμ_nn σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    linarith
  have hp_pos : 0 < moveProb M i := by
    unfold moveProb; rw [← Reveal.away_sum hlaw i]
    exact lt_of_lt_of_le hμ_swap_pos (Finset.single_le_sum (fun σ _ => hμ_nn σ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij.symm]⟩))
  have hq_pos : 0 < moveProb M j := by
    unfold moveProb; rw [← Reveal.away_sum hlaw j]
    exact lt_of_lt_of_le hμ_swap_pos (Finset.single_le_sum (fun σ _ => hμ_nn σ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij]⟩))
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  have hcrit_δ : (1 + 2 * M i j) * doubleFixProb M i j < 1 := by
    have hc := hcrit i j' (hj'.symm ▸ hpos)
    rw [hj'] at hc
    rw [← hj', doubleFix_eq_face_div hdiag i j', hj', mul_div_assoc', div_lt_one hZ]
    exact hc
  have hz_eq := doubleArrow_eq_sq_doubleFix hsym hdiag hij
  have hδ_nn : 0 ≤ doubleFixProb M i j := Finset.sum_nonneg fun σ _ => hμ_nn σ
  have hz_nn : 0 ≤ doubleArrowProb M i j := Finset.sum_nonneg fun σ _ => hμ_nn σ
  have hw_le : M i j ≤ 1 := hcap i j
  have hz_le_δ : doubleArrowProb M i j ≤ doubleFixProb M i j := by
    rw [hz_eq]
    have hsq1 : M i j ^ 2 ≤ 1 := by nlinarith [hpos, hw_le]
    nlinarith [hsq1, hδ_nn]
  have hz_le_third : doubleArrowProb M i j ≤ 1 / 3 := by
    rw [hz_eq]
    have h1 : 3 * M i j ^ 2 ≤ 1 + 2 * M i j := by nlinarith [hpos, hw_le]
    nlinarith [hcrit_δ, hδ_nn]
  have hh_le := arrowProb_le_half_weight hsym hdiag hnn hij
  have hpq_bound : min (2 * arrowProb M i j) (1 / 3) ≤
      moveProb M i + moveProb M j - 2 * arrowProb M i j := by
    have h1 : 1 - doubleFixProb M i j - doubleArrowProb M i j ≤
        moveProb M i + moveProb M j - 2 * arrowProb M i j := by linarith [hY_nn]
    have h2 : (2 * M i j - M i j ^ 2) / (1 + 2 * M i j) ≤
        1 - doubleFixProb M i j - doubleArrowProb M i j := by
      rw [hz_eq, div_le_iff₀ (by linarith [hpos] : 0 < 1 + 2 * M i j)]
      nlinarith [hcrit_δ, hpos, hw_le, hδ_nn]
    have h3 : min (2 * arrowProb M i j) (1 / 3) ≤
        (2 * M i j - M i j ^ 2) / (1 + 2 * M i j) := by
      rcases le_total (M i j) (1 / 3) with hw | hw
      · refine (min_le_left _ _).trans ?_
        have h4 : M i j ≤ (2 * M i j - M i j ^ 2) / (1 + 2 * M i j) := by
          rw [le_div_iff₀ (by linarith [hpos] : 0 < 1 + 2 * M i j)]; nlinarith [hpos, hw]
        linarith [hh_le, h4]
      · refine (min_le_right _ _).trans ?_
        rw [le_div_iff₀ (by linarith [hpos] : 0 < 1 + 2 * M i j)]; nlinarith [hw, hw_le]
    exact h3.trans (h2.trans h1)
  refine ⟨⟨hp_pos, hp_lt⟩, ⟨hq_pos, hq_lt⟩, ⟨hh_pos, hh_le⟩,
    ⟨hz_nn, hz_le_δ, by linarith [hX_nn], hz_le_third⟩,
    ⟨hX_nn, hB_nn, hA_nn, hY_nn⟩, hpq_bound, ?_, ?_⟩
  · linarith [hB_nn, hA_nn, hY_nn, hz_le_δ, hX_nn, hsum7, hB_eq, hA_eq, hX1_eq, hX2_eq, hY_eq]
  · linarith [hA_nn, hY_nn]

end GibbsEdgeConstraints

end TwoEnds
end Lieb
