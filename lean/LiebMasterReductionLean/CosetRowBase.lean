module

public import LiebMasterReductionLean.GainCoerce

/-!
# Soundness of the scalar row-comparison certificates `(r11)` for Proposition 6.3

Provides `RowTree`, `checkRowTree3` / `checkRowTree4`, their soundness proofs
`checkRowTree3_sound` / `checkRowTree4_sound`, and the analytic origin bounds
(`0 ≤ s ≤ 1/256`) for both cubic (`a = 3`) and quartic (`a = 4`) row comparisons.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Real
open scoped ComplexOrder Classical

namespace Lieb
namespace CosetCert

open Fixed EdgeCert

private lemma u_pos_z : (0 : ℤ) < U := Fixed.unit_z
private lemma u_pos_r : (0 : ℝ) < U := Fixed.unit_pos

/-- Integer square root helper returning `ℤ` (`isqrtZ n ≤ √n < isqrtZ n + 1`). -/
def isqrtZ (n : ℤ) : ℤ := (Nat.sqrt n.toNat : ℤ)

lemma isqrtZ_sq_le {n : ℤ} (hn : 0 ≤ n) : isqrtZ n * isqrtZ n ≤ n := by
  unfold isqrtZ
  have h := Nat.sqrt_le n.toNat
  have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  exact le_trans (by exact_mod_cast h : (↑(Nat.sqrt n.toNat) : ℤ) * ↑(Nat.sqrt n.toNat) ≤ ↑n.toNat) hcast.le

lemma lt_isqrtZ_succ_sq {n : ℤ} (hn : 0 ≤ n) : n < (isqrtZ n + 1) * (isqrtZ n + 1) := by
  unfold isqrtZ
  have h := Nat.lt_succ_sqrt n.toNat
  have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  have hnat : n.toNat < (Nat.sqrt n.toNat + 1) * (Nat.sqrt n.toNat + 1) := by
    simpa [Nat.succ_eq_add_one] using h
  exact hcast ▸ (by exact_mod_cast hnat)

lemma isqrtZ_nonneg (n : ℤ) : 0 ≤ isqrtZ n := Nat.cast_nonneg _

/-- Clean scaled square-root upper bound: if `x ≤ (n : ℝ) / U^2` (`n ≥ 0`), then `√x ≤ val (isqrtZ n + 1)`. -/
lemma sqrt_le_val_isqrtZ_add_one {x : ℝ} {n : ℤ} (hn : 0 ≤ n) (hx : x ≤ (n : ℝ) / (U : ℝ) ^ 2) :
    Real.sqrt x ≤ val (isqrtZ n + 1) := by
  have hnn : 0 ≤ val (isqrtZ n + 1) := Fixed.val_nonneg.mpr (by have := isqrtZ_nonneg n; omega)
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  have hlt : (n : ℝ) < ((isqrtZ n + 1 : ℤ) : ℝ) ^ 2 := by
    have := lt_isqrtZ_succ_sq hn
    have h' : (n : ℝ) < ((isqrtZ n + 1 : ℤ) : ℝ) * ((isqrtZ n + 1 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  unfold val; rw [div_pow]
  exact hx.trans (div_le_div_of_nonneg_right hlt.le (by positivity))

/-- Clean scaled square-root lower bound: if `(n : ℝ) / U^2 ≤ x` (`n ≥ 0`), then `val (isqrtZ n) ≤ √x`. -/
lemma val_isqrtZ_le_sqrt {x : ℝ} {n : ℤ} (hn : 0 ≤ n) (hx : (n : ℝ) / (U : ℝ) ^ 2 ≤ x) :
    val (isqrtZ n) ≤ Real.sqrt x := by
  have hle : ((isqrtZ n : ℤ) : ℝ) ^ 2 ≤ (n : ℝ) := by
    have := isqrtZ_sq_le hn
    have h' : ((isqrtZ n : ℤ) : ℝ) * ((isqrtZ n : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hsq : val (isqrtZ n) ^ 2 ≤ x := by
    unfold val; rw [div_pow]
    exact (div_le_div_of_nonneg_right hle (by positivity)).trans hx
  exact Real.le_sqrt_of_sq_le hsq

/-- Argument passed to `expHi` inside `rpowHi`. -/
def rpowHiArg (x num den : ℤ) : ℤ :=
  ceilDiv (num * (if 0 ≤ num then fastLogHi x.toNat U.toNat else fastLogLo x.toNat U.toNat)) den

/-- Exact diagonal constraints `(r8)` for a cubic packet (`a = 3`). -/
structure CubicDiagCond (s p m b : ℝ) : Prop where
  hs0 : 0 ≤ s
  hs1 : s ≤ 3
  hp1 : 1 ≤ p
  hp6 : p ≤ 6
  hm0 : 0 ≤ m
  hmp : m ≤ p
  hb0 : 0 ≤ b
  hv_abs : |p - 1 - s| ≤ 2 * (s / 3) ^ (3 / 2 : ℝ)
  hp_ge_2s : 2 * s ≤ p
  hm_pow :
    let v := p - 1 - s
    let T := 2 * (s / 3) ^ (3 / 2 : ℝ)
    let M0 := max (1 + v) (1 - v / 2 + Real.sqrt (3 * (T ^ 2 - v ^ 2)) / 2)
    m ^ 5 ≤ min (M0 ^ 4 * p) (M0 ^ 5 + s ^ 5)
  hb_ge : (1 + s) ^ (2 / 3 : ℝ) ≤ 1 + b

/-- Target scalar row inequality `(r11)` for a cubic packet (`a = 3, α = 4/5, γ = 37/100`). -/
def R11CubicGoal (p m b x : ℝ) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧
    let e := Balance.radius x - b
    let f := m / p
    let M := m ^ 2 / p ^ (2 / 5 : ℝ)
    let B := (4 : ℝ) ^ (-37 / 250 : ℝ) * p ^ (4 / 15 : ℝ)
    exp (l * f) * (M * exp (-l) + B * e ^ 2) ≤ exp (12 * TwoEnds.gain x / 5)

/-- Exact diagonal constraints `(r9)`-`(r10)` for a quartic packet (`a = 4`). -/
structure QuarticDiagCond (s p d V m b : ℝ) : Prop where
  hs0 : 0 ≤ s
  hs1 : s ≤ 6
  hp1 : 1 ≤ p
  hp24 : p ≤ 24
  hd0 : 0 ≤ d
  hV0 : 0 ≤ V
  hm0 : 0 ≤ m
  hmp : m ≤ p
  hb0 : 0 ≤ b
  hp_lo1 : 1 + s / 3 ≤ p
  hp_lo2 : s ≤ p
  hp_lo3 : 1 + s - (2 * s / 3) ^ (3 / 2 : ℝ) - s ^ 2 / 4 ≤ p
  hp_hi : p ≤ (1 + s / 2) ^ 2 + (2 * s / 3) ^ (3 / 2 : ℝ) - V / 4
  hd_hi1 : d ≤ 1 - s / 6
  hd_hi2 : d ≤ 1 - s + (2 * s / 3) ^ (3 / 2 : ℝ) + s ^ 2 / 4
  hV_hi1 : V ≤ s ^ 2
  hV_hi2 : V ≤ s
  hV_hi3 : V ≤ 6 - s
  hb_ge1 : Real.sqrt (1 + s) ≤ 1 + b
  hb_ge2 : 0 < s →
    let μ := 1 + s / 2
    μ * exp (-(V / s ^ 2) * (log μ - (μ - 1) / μ)) ≤ 1 + b
  hm_bound :
    let Mklein := min (min 4 (1 + s ^ 2 / 4)) (min (1 + s / 2) ((p + 1 + 4 * Real.sqrt p) / 6))
    m ^ 5 ≤ Mklein ^ 4 * p ∨ m ^ 5 ≤ ((p + d) ^ 5 + (p - d) ^ 5) / 32

/-- Target scalar row inequality `(r11)` for a quartic packet (`a = 4, α = 3/5, γ = 37/100`). -/
def R11QuarticGoal (p m b x : ℝ) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧
    let e := Balance.radius x - b
    let f := m / p
    let M := m ^ 2 / p ^ (4 / 5 : ℝ)
    let B := (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) * p ^ (1 / 5 : ℝ)
    exp (l * f) * (M * exp (-l) + B * e ^ 2) ≤ exp (12 * TwoEnds.gain x / 5)

inductive RowTree where
  | empty
  | easy
  | segs (skip : ℕ) (ws : List (ℕ × ℕ × ℕ))
  | splitS (mid : ℤ) (l r : RowTree)
  | splitP (mid : ℤ) (l r : RowTree)
  deriving Repr

/-- Check a single radius segment `(j0, j1, k)` for `(r11)`. -/
def checkR11Seg (M B f b : ℤ) (j0 j1 k : ℕ) : Bool :=
  let F := (rTableTree.get j0).2
  let r := (rTableTree.get j1).1
  let dr := r - b
  let D := ceilDiv (B * dr * dr) (U * U)
  decide (j0 ≤ j1 ∧ j1 ≤ 1350 ∧ k ≤ 100 ∧ 0 ≤ dr) &&
  if k == 0 then
    decide (M + D ≤ F)
  else
    let Mt := up M (tilt100Tree.get k)
    let mul := expNegLo (ceilDiv ((k : ℤ) * f) 10)
    decide (Mt + D ≤ dn F mul)

/-- Check contiguous segment list covering `[cur, 1350]`. -/
def checkR11SegList (M B f b : ℤ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | cur, [] => decide (cur = 1351)
  | cur, (j0, j1, k) :: rest =>
      decide (j0 = cur) && checkR11Seg M B f b j0 j1 k && checkR11SegList M B f b (j1 + 1) rest

/-- Shared leaf verifier given certified integer bounds `(M, B, f, b)` on a box. -/
def checkR11LeafCommon (M B f b : ℤ) : RowTree → Bool
  | .easy => decide (M ≤ U ∧ B ≤ 82 * U / 100)
  | .segs skip ws =>
      decide (1 ≤ skip ∧ skip ≤ 1351) &&
      (if skip == 1 then decide ((rTableTree.get 0).1 < b ∨ (M ≤ U ∧ B ≤ U))
       else decide ((rTableTree.get (skip - 1)).1 < b)) &&
      checkR11SegList M B f b skip ws
  | _ => false

def checkRowLeaf3 (s0 s1 p0 p1 : ℤ) (leaf : RowTree) : Bool :=
  let T := 2 * isqrtZ (ceilDiv (s1 * s1 * s1) (27 * U)) + 2
  let p := max p0 (max (2 * s0) (U + s0 - T))
  let q := min p1 (U + s1 + T)
  if q < p then
    match leaf with | .empty => decide (0 ≤ s1) | _ => false
  else
    let v := p - U - s1
    let w := q - U - s0
    let h := max 0 (max v (-w))
    let rad := max 0 (T * T - h * h)
    let m0 := max (U + w) (U - v / 2 + isqrtZ (3 * rad) / 2 + 1)
    let b := rpowLo (U + s0) 2 3 - U
    let m1 := up (rpowHi m0 4 5) (rpowHi q 1 5)
    let m2Arg := ceilDiv (m0 ^ 5 + s1 ^ 5) (U ^ 4)
    let m2 := rpowHi m2Arg 1 5
    let m := min q (min m1 m2)
    let pPow := rpowLo p 2 5
    let factor := rpowHi (4 * U) (-37) 250
    let M := ceilDiv (m * m) pPow
    let B := up factor (rpowHi q 4 15)
    let f := min U (ceilDiv (m * U) p)
    decide (0 < s0 ∧ s1 ≤ 3 * U ∧ U ≤ p ∧ q ≤ 6 * U ∧ 0 < m0 ∧ 0 < m2Arg ∧ 0 < pPow ∧
      0 ≤ m ∧ 0 ≤ b ∧ 0 ≤ M ∧ 0 ≤ B ∧ 0 ≤ f ∧
      rpowHiArg m0 4 5 ≤ 12 * U ∧ rpowHiArg q 1 5 ≤ 12 * U ∧ rpowHiArg m2Arg 1 5 ≤ 12 * U ∧
      rpowHiArg (4 * U) (-37) 250 ≤ 12 * U ∧ rpowHiArg q 4 15 ≤ 12 * U) &&
    checkR11LeafCommon M B f b leaf

/-- Check cubic leaf (`a = 3`) on `[s0, s1] × [p0, p1]`. -/
def checkRowTree3 (s0 s1 p0 p1 : ℤ) : RowTree → Bool
  | .splitS mid l r => decide (s0 ≤ mid ∧ mid ≤ s1) && checkRowTree3 s0 mid p0 p1 l && checkRowTree3 mid s1 p0 p1 r
  | .splitP mid l r => decide (p0 ≤ mid ∧ mid ≤ p1) && checkRowTree3 s0 s1 p0 mid l && checkRowTree3 s0 s1 mid p1 r
  | leaf => checkRowLeaf3 s0 s1 p0 p1 leaf

def checkRowLeaf4 (s0 s1 p0 p1 : ℤ) (leaf : RowTree) : Bool :=
  let p := max p0 (U + s0 / 3)
  let q := min p1 (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U) + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1)
  if q < p then
    match leaf with | .empty => decide (0 ≤ s1) | _ => false
  else
    let mu := U + s0 / 2
    let V := min U (min (ceilDiv (U * U) s0) (ceilDiv ((6 * U - s0) * U * U) (s0 * s0)))
    let arg := ceilDiv (V * (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu)) U
    let b := max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg)) - U
    let dK := min (4 * U) (min (U + ceilDiv (s1 * s1) (4 * U))
        (min (U + ceilDiv s1 2) (ceilDiv (q + U + 4 * (isqrtZ (q * U) + 1)) 6)))
    let mK := up (rpowHi dK 4 5) (rpowHi q 1 5)
    let Dhi := min (U - s0 / 6) (U - s0 + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1 + ceilDiv (s1 * s1) (4 * U))
    let mPArg := ceilDiv ((q + Dhi) ^ 5 + (q - Dhi) ^ 5) (32 * U ^ 4)
    let mP := rpowHi mPArg 1 5
    let m := min q (max mK mP)
    let pPow := rpowLo p 4 5
    let c33 := ceilDiv (33 * U) 32
    let factor := up (rpowHi c33 1 5) (rpowHi (5 * U) (-37) 125)
    let M := ceilDiv (m * m) pPow
    let B := up factor (rpowHi q 1 5)
    let f := min U (ceilDiv (m * U) p)
    decide (0 < s0 ∧ s1 ≤ 6 * U ∧ U ≤ p ∧ q ≤ 24 * U ∧ 0 < dK ∧ 0 ≤ Dhi ∧ Dhi ≤ q ∧
      0 < mPArg ∧ 0 < pPow ∧ 0 ≤ arg ∧ 0 ≤ m ∧ 0 ≤ b ∧ 0 ≤ M ∧ 0 ≤ B ∧ 0 ≤ f ∧
      rpowHiArg dK 4 5 ≤ 12 * U ∧ rpowHiArg q 1 5 ≤ 12 * U ∧ rpowHiArg mPArg 1 5 ≤ 12 * U ∧
      rpowHiArg c33 1 5 ≤ 12 * U ∧ rpowHiArg (5 * U) (-37) 125 ≤ 12 * U) &&
    checkR11LeafCommon M B f b leaf

/-- Check quartic leaf (`a = 4`) on `[s0, s1] × [p0, p1]`. -/
def checkRowTree4 (s0 s1 p0 p1 : ℤ) : RowTree → Bool
  | .splitS mid l r => decide (s0 ≤ mid ∧ mid ≤ s1) && checkRowTree4 s0 mid p0 p1 l && checkRowTree4 mid s1 p0 p1 r
  | .splitP mid l r => decide (p0 ≤ mid ∧ mid ≤ p1) && checkRowTree4 s0 s1 p0 mid l && checkRowTree4 s0 s1 mid p1 r
  | leaf => checkRowLeaf4 s0 s1 p0 p1 leaf

section CommonSoundness

lemma checkR11SegList_cover {M B f b : ℤ} {cur : ℕ} {ws : List (ℕ × ℕ × ℕ)}
    (hws : checkR11SegList M B f b cur ws = true) {j : ℕ} (hj1 : cur ≤ j) (hj2 : j ≤ 1350) :
    ∃ j0 j1 k, j0 ≤ j ∧ j ≤ j1 ∧ checkR11Seg M B f b j0 j1 k = true := by
  induction ws generalizing cur with
  | nil =>
    simp only [checkR11SegList, decide_eq_true_eq] at hws; omega
  | cons seg rest ih =>
    rcases seg with ⟨j0, j1, k⟩
    simp only [checkR11SegList, Bool.and_eq_true, decide_eq_true_eq] at hws
    obtain ⟨⟨rfl, hseg⟩, hrest⟩ := hws
    rcases le_total j j1 with hle | hge
    · exact ⟨j0, j1, k, hj1, hle, hseg⟩
    · rcases eq_or_lt_of_le hge with rfl | hlt
      · exact ⟨j0, j1, k, hj1, le_rfl, hseg⟩
      · exact ih hrest (Nat.succ_le_of_lt hlt)

/-- Shared soundness theorem for `(r11)` leaves. -/
lemma r11LeafCommon_sound {M B f b : ℤ} {M_r B_r f_r b_r x : ℝ} {leaf : RowTree}
    (hleaf : checkR11LeafCommon M B f b leaf = true)
    (_hM_nn : 0 ≤ M_r) (_hB_nn : 0 ≤ B_r) (_hf_nn : 0 ≤ f_r) (hb_nn : 0 ≤ b_r)
    (hM_le : M_r ≤ val M) (hB_le : B_r ≤ val B) (hf_le : f_r ≤ val f) (hb_ge : val b ≤ b_r)
    (hM_z : 0 ≤ M) (hB_z : 0 ≤ B) (hf_z : 0 ≤ f) (_hb_z : 0 ≤ b)
    (hx : 0 ≤ x) (hbr : b_r ≤ Balance.radius x)
    (htail : 40 ≤ x → M_r + B_r * (Balance.radius x - b_r) ^ 2 ≤ 4 * x ^ 2) :
    ∃ l : ℝ, 0 ≤ l ∧
      exp (l * f_r) * (M_r * exp (-l) + B_r * (Balance.radius x - b_r) ^ 2) ≤
      exp (12 * TwoEnds.gain x / 5) := by
  set r := Balance.radius x
  set e := r - b_r
  have he_nn : 0 ≤ e := sub_nonneg.mpr hbr
  have he_le_r : e ≤ r := by dsimp only [e]; linarith
  cases leaf with
  | empty | splitS _ _ _ | splitP _ _ _ => simp [checkR11LeafCommon] at hleaf
  | easy =>
    simp only [checkR11LeafCommon, decide_eq_true_eq] at hleaf
    refine ⟨0, le_rfl, ?_⟩
    simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul]
    have hM1 : M_r ≤ 1 := hM_le.trans ((Fixed.val_le.mpr hleaf.1).trans_eq val_U)
    have hB82 : B_r ≤ 82 / 100 := by
      have h1 : val (82 * U / 100) ≤ 82 / 100 := by
        have h := val_floor_div_le (82 * U) (by norm_num : (0 : ℤ) < 100)
        refine h.trans_eq ?_; unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      exact hB_le.trans ((Fixed.val_le.mpr hleaf.2).trans h1)
    have hr_nn : 0 ≤ r := by dsimp only [r]; unfold Balance.radius; positivity
    have he2 : e ^ 2 ≤ r ^ 2 := by nlinarith
    have hrc := rcoerce hx
    nlinarith
  | segs skip ws =>
    simp only [checkR11LeafCommon, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    obtain ⟨⟨⟨hskip1, hskip2⟩, hbase⟩, hws⟩ := hleaf
    rcases le_total 40 x with hx40 | hx40
    · refine ⟨0, le_rfl, ?_⟩
      simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul]
      exact (htail hx40).trans (rcoerce_large hx40)
    rcases le_total x (1 / 8) with hx18 | hx18
    · have hr0 : r ≤ val (rTableTree.get 0).1 := by
        have hcert := rTable_cert
        simp only [checkRTable, Bool.and_eq_true, decide_eq_true_eq] at hcert
        rw [hcert.1]; dsimp only
        have hr1 : r ≤ 1 / 72 := by
          rcases hx.eq_or_lt with rfl | hpos
          · norm_num [r, Balance.radius]
          · exact (gain_small_x hpos hx18).2.2
        have hceil : (1 : ℝ) / 72 ≤ val (ceilDiv U 72) := by
          have := le_val_ceilDiv U (by norm_num : (0 : ℤ) < 72); rw [val_U] at this; simpa using this
        exact hr1.trans hceil
      by_cases hs1 : skip = 1
      · rw [ite_eq_left (beq_iff_eq.mpr hs1)] at hbase
        simp only [decide_eq_true_eq] at hbase
        rcases hbase with hlt | ⟨hM1, hB1⟩
        · exfalso
          have : val (rTableTree.get 0).1 < val b := Fixed.val_lt.mpr hlt
          linarith
        · refine ⟨0, le_rfl, ?_⟩
          simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul]
          have hM1' : M_r ≤ 1 := hM_le.trans ((Fixed.val_le.mpr hM1).trans_eq val_U)
          have hB1' : B_r ≤ 1 := hB_le.trans ((Fixed.val_le.mpr hB1).trans_eq val_U)
          have hr_nn : 0 ≤ r := by dsimp only [r]; unfold Balance.radius; positivity
          have he2 : e ^ 2 ≤ r ^ 2 := by nlinarith
          have hrc := rcoerce_small hx hx18
          nlinarith [sq_nonneg r]
      · rw [ite_eq_right (by simp [hs1])] at hbase
        simp only [decide_eq_true_eq] at hbase
        exfalso
        have hmono := (rTable_mono (i := 0) (j := skip - 1) (by omega) (by omega)).1
        have : val (rTableTree.get 0).1 < val b :=
          (Fixed.val_le.mpr hmono).trans_lt (Fixed.val_lt.mpr hbase)
        linarith
    · obtain ⟨⟨j, hj1, hj2, hrj, hFj⟩, _⟩ := rTable_cover_mid hx18 hx40
      have hskip_le : skip ≤ j := by
        by_contra! hlt
        by_cases hs1 : skip = 1
        · omega
        · rw [ite_eq_right (by simp [hs1])] at hbase
          simp only [decide_eq_true_eq] at hbase
          have hmono := (rTable_mono (i := j) (j := skip - 1) (by omega) (by omega)).1
          have : val (rTableTree.get j).1 < val b :=
            (Fixed.val_le.mpr hmono).trans_lt (Fixed.val_lt.mpr hbase)
          linarith
      obtain ⟨j0, j1, k, hj0_le, hj_le1, hseg⟩ := checkR11SegList_cover hws hskip_le hj2
      simp only [checkR11Seg, Bool.and_eq_true, decide_eq_true_eq] at hseg
      obtain ⟨⟨hj01, hj1_1350, hk100, hdr_nn⟩, hchk⟩ := hseg
      set F := (rTableTree.get j0).2
      set r1 := (rTableTree.get j1).1
      set dr := r1 - b
      set D := ceilDiv (B * dr * dr) (U * U)
      have hF_le : val F ≤ exp (12 * TwoEnds.gain x / 5) :=
        (Fixed.val_le.mpr (rTable_mono hj0_le hj2).2).trans hFj
      have hr_le : r ≤ val r1 :=
        hrj.trans (Fixed.val_le.mpr (rTable_mono hj_le1 hj1_1350).1)
      have he_le_dr : e ≤ val dr := by
        have hveq : val dr = val r1 - val b := by dsimp only [dr]; unfold val; push_cast; ring
        linarith
      have hD_ge : B_r * e ^ 2 ≤ val D := by
        have h1 : B_r * e ^ 2 ≤ val B * val dr ^ 2 := by
          have hdr_r : 0 ≤ val dr := Fixed.val_nonneg.mpr hdr_nn
          have hB_r : 0 ≤ val B := Fixed.val_nonneg.mpr hB_z
          exact mul_le_mul hB_le (pow_le_pow_left₀ he_nn he_le_dr 2) (sq_nonneg _) hB_r
        have h2 : val B * val dr ^ 2 = val (B * dr * dr) / (U * U : ℤ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
        have h3 : val (B * dr * dr) / ((U * U : ℤ) : ℝ) ≤ val D :=
          le_val_ceilDiv (B * dr * dr) (mul_pos Fixed.unit_z Fixed.unit_z)
        linarith
      by_cases hk0 : k = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hk0)] at hchk
        simp only [decide_eq_true_eq] at hchk
        refine ⟨0, le_rfl, ?_⟩
        simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul]
        have hsum : val M + val D ≤ val F := by
          have h := Fixed.val_le.mpr hchk
          have hveq : val (M + D) = val M + val D := by unfold val; push_cast; ring
          linarith
        linarith
      · rw [ite_eq_right (by simp [hk0])] at hchk
        simp only [decide_eq_true_eq] at hchk
        set l : ℝ := (k : ℝ) / 10
        refine ⟨l, by positivity, ?_⟩
        have hMt_ge : M_r * exp (-l) ≤ val (up M (tilt100Tree.get k)) := by
          have ht := tilt100_sound hk100
          have h1 : M_r * exp (-l) ≤ val M * val (tilt100Tree.get k) :=
            mul_le_mul hM_le ht (Real.exp_pos _).le (Fixed.val_nonneg.mpr hM_z)
          exact h1.trans (le_val_up _ _)
        have hkf_nn : 0 ≤ ceilDiv ((k : ℤ) * f) 10 := by
          unfold ceilDiv
          exact Int.ediv_nonneg (by nlinarith [Nat.cast_nonneg (α := ℤ) k]) (by norm_num)
        have hkf_ge : l * f_r ≤ val (ceilDiv ((k : ℤ) * f) 10) := by
          have h1 : l * f_r ≤ ((k : ℝ) / 10) * val f := mul_le_mul_of_nonneg_left hf_le (by positivity)
          have h2 : ((k : ℝ) / 10) * val f = val ((k : ℤ) * f) / (10 : ℤ) := by
            unfold val; push_cast; ring
          have h3 := le_val_ceilDiv ((k : ℤ) * f) (by norm_num : (0 : ℤ) < 10)
          linarith
        have hmul_le : val (expNegLo (ceilDiv ((k : ℤ) * f) 10)) ≤ exp (-(l * f_r)) :=
          (expNeg_sound hkf_nn).1.trans (Real.exp_le_exp.mpr (by linarith))
        have hmul_nn : 0 ≤ val (expNegLo (ceilDiv ((k : ℤ) * f) 10)) := by
          have h0 : 0 ≤ expLo (-ceilDiv ((k : ℤ) * f) 10) := expLo_nonneg _
          unfold expLo at h0
          rw [ite_eq_left (by omega), neg_neg] at h0
          exact Fixed.val_nonneg.mpr h0
        have hF_nn : 0 ≤ val F := by
          have := rTable_mono (i := 0) (j := j0) (Nat.zero_le _) (hj01.trans hj1_1350)
          have hcert := rTable_cert
          simp only [checkRTable, Bool.and_eq_true, decide_eq_true_eq] at hcert
          have h0 : (rTableTree.get 0).2 = U := by rw [hcert.1]
          have : U ≤ F := h0 ▸ this.2
          exact Fixed.val_nonneg.mpr (Fixed.unit_z.le.trans this)
        have hrhs : val (dn F (expNegLo (ceilDiv ((k : ℤ) * f) 10))) ≤
            exp (12 * TwoEnds.gain x / 5) * exp (-(l * f_r)) := by
          calc val (dn F (expNegLo (ceilDiv ((k : ℤ) * f) 10)))
              ≤ val F * val (expNegLo (ceilDiv ((k : ℤ) * f) 10)) := val_dn_le _ _
            _ ≤ exp (12 * TwoEnds.gain x / 5) * exp (-(l * f_r)) :=
                mul_le_mul hF_le hmul_le hmul_nn (Real.exp_pos _).le
        have hcomb : val (up M (tilt100Tree.get k)) + val D ≤
            val (dn F (expNegLo (ceilDiv ((k : ℤ) * f) 10))) := by
          have h := Fixed.val_le.mpr hchk
          have hveq : val (up M (tilt100Tree.get k) + D) = val (up M (tilt100Tree.get k)) + val D := by
            unfold val; push_cast; ring
          linarith
        have hmid : M_r * exp (-l) + B_r * e ^ 2 ≤ exp (12 * TwoEnds.gain x / 5) * exp (-(l * f_r)) := by
          linarith
        have hmul_exp := mul_le_mul_of_nonneg_left hmid (Real.exp_pos (l * f_r)).le
        calc exp (l * f_r) * (M_r * exp (-l) + B_r * e ^ 2)
            ≤ exp (l * f_r) * (exp (12 * TwoEnds.gain x / 5) * exp (-(l * f_r))) := hmul_exp
          _ = exp (12 * TwoEnds.gain x / 5) := by
              rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end CommonSoundness

section CubicSoundness

private lemma rpow_three_halves_sq {u : ℝ} (hu : 0 ≤ u) : (u ^ (3 / 2 : ℝ)) ^ 2 = u ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  norm_num

private lemma cubic_T_bound {s : ℝ} {s1 : ℤ} (hs0 : 0 ≤ s) (hs1 : s ≤ val s1) (hs1_nn : 0 ≤ s1) :
    2 * (s / 3) ^ (3 / 2 : ℝ) ≤ val (2 * isqrtZ (ceilDiv (s1 * s1 * s1) (27 * U)) + 2) := by
  set c := ceilDiv (s1 * s1 * s1) (27 * U)
  have hc_nn : 0 ≤ c := by dsimp only [c]; unfold ceilDiv; exact Int.ediv_nonneg (by have := u_pos_z; nlinarith) (by have := u_pos_z; omega)
  have hsq : ((s / 3) ^ (3 / 2 : ℝ)) ^ 2 ≤ (c : ℝ) / (U : ℝ) ^ 2 := by
    rw [rpow_three_halves_sq (by linarith)]
    have h1 : (s / 3) ^ 3 ≤ (val s1 / 3) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : (val s1 / 3) ^ 3 = ((s1 * s1 * s1 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) / (U : ℝ) ^ 2 := by
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']; ring
    have h3 : ((s1 * s1 * s1 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) ≤ (c : ℝ) :=
      int_le_ceilDiv (s1 * s1 * s1) (by have := u_pos_z; omega)
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right h3 (by positivity)))
  have hrt : (s / 3) ^ (3 / 2 : ℝ) ≤ val (isqrtZ c + 1) := by
    have hnn : 0 ≤ (s / 3) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [← Real.sqrt_sq hnn]
    exact sqrt_le_val_isqrtZ_add_one hc_nn hsq
  have hveq : val (2 * isqrtZ c + 2) = 2 * val (isqrtZ c + 1) := by unfold val; push_cast; ring
  linarith

set_option maxHeartbeats 1800000 in
private theorem checkRowLeaf3_sound {s0 s1 p0 p1 : ℤ} {t : RowTree}
    (ht : checkRowLeaf3 s0 s1 p0 p1 t = true)
    {s p m b x : ℝ} (hs0 : val s0 ≤ s) (hs1 : s ≤ val s1) (hp0 : val p0 ≤ p) (hp1 : p ≤ val p1)
    (hcond : CubicDiagCond s p m b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R11CubicGoal p m b x := by
  unfold checkRowLeaf3 at ht
  dsimp only at ht
  set T := 2 * isqrtZ (ceilDiv (s1 * s1 * s1) (27 * U)) + 2
  set pLo := max p0 (max (2 * s0) (U + s0 - T))
  set qHi := min p1 (U + s1 + T)
  have hs1_nn : 0 ≤ s1 := by
    have : (0 : ℝ) ≤ val s1 := hcond.hs0.trans hs1
    exact Fixed.val_nonneg.mp this
  have hT_ge : 2 * (s / 3) ^ (3 / 2 : ℝ) ≤ val T := cubic_T_bound hcond.hs0 hs1 hs1_nn
  have hv_lo : -val T ≤ p - 1 - s := by linarith [(abs_le.mp hcond.hv_abs).1]
  have hv_hi : p - 1 - s ≤ val T := by linarith [(abs_le.mp hcond.hv_abs).2]
  have hpLo_le : val pLo ≤ p := by
    dsimp only [pLo]
    have h1 : val (2 * s0) ≤ p := by
      have : val (2 * s0) = 2 * val s0 := by unfold val; push_cast; ring
      linarith [hcond.hp_ge_2s]
    have h2 : val (U + s0 - T) ≤ p := by
      have : val (U + s0 - T) = 1 + val s0 - val T := by rw [← val_U]; unfold val; push_cast; ring
      linarith
    rcases le_total p0 (max (2 * s0) (U + s0 - T)) with h | h
    · rw [max_eq_right h]
      rcases le_total (2 * s0) (U + s0 - T) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1
    · rw [max_eq_left h]; exact hp0
  have hp_le_qHi : p ≤ val qHi := by
    dsimp only [qHi]
    have h2 : p ≤ val (U + s1 + T) := by
      have : val (U + s1 + T) = 1 + val s1 + val T := by rw [← val_U]; unfold val; push_cast; ring
      linarith
    rcases le_total p1 (U + s1 + T) with h | h
    · rw [min_eq_left h]; exact hp1
    · rw [min_eq_right h]; exact h2
  split_ifs at ht with hqp
  · exfalso
    have : val qHi < val pLo := Fixed.val_lt.mpr hqp
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hs0_pos, hs1_le, hUp, hq6, hm0_pos, hm2A_pos, hpPow_pos, hm_nn, hb_nn, hM_nn, hB_nn, hf_nn,
      harg1, harg2, harg3, harg4, harg5⟩, hleaf⟩ := ht
    set vLo := pLo - U - s1
    set wHi := qHi - U - s0
    set hZ := max 0 (max vLo (-wHi))
    set rad := max 0 (T * T - hZ * hZ)
    set m0 := max (U + wHi) (U - vLo / 2 + isqrtZ (3 * rad) / 2 + 1)
    set bZ := rpowLo (U + s0) 2 3 - U
    set m1 := up (rpowHi m0 4 5) (rpowHi qHi 1 5)
    set m2Arg := ceilDiv (m0 ^ 5 + s1 ^ 5) (U ^ 4)
    set m2 := rpowHi m2Arg 1 5
    set mZ := min qHi (min m1 m2)
    set pPow := rpowLo pLo 2 5
    set factor := rpowHi (4 * U) (-37) 250
    set MZ := ceilDiv (mZ * mZ) pPow
    set BZ := up factor (rpowHi qHi 4 15)
    set fZ := min U (ceilDiv (mZ * U) pLo)
    have hv_real_lo : val vLo ≤ p - 1 - s := by
      have : val vLo = val pLo - 1 - val s1 := by dsimp only [vLo]; rw [← val_U]; unfold val; push_cast; ring
      linarith
    have hv_real_hi : p - 1 - s ≤ val wHi := by
      have : val wHi = val qHi - 1 - val s0 := by dsimp only [wHi]; rw [← val_U]; unfold val; push_cast; ring
      linarith
    have hh_le_abs : val hZ ≤ |p - 1 - s| := by
      dsimp only [hZ]
      have h1 : val (max vLo (-wHi)) ≤ |p - 1 - s| := by
        rcases le_total vLo (-wHi) with h | h
        · rw [max_eq_right h]
          have : val (-wHi) = -val wHi := by unfold val; push_cast; ring
          rw [this]; exact (by linarith : -val wHi ≤ -(p - 1 - s)).trans (neg_le_abs _)
        · rw [max_eq_left h]
          exact hv_real_lo.trans (le_abs_self _)
      rcases le_total 0 (max vLo (-wHi)) with h | h
      · rw [max_eq_right h]; exact h1
      · rw [max_eq_left h, Fixed.val_zero]; exact abs_nonneg _
    have hM0_le :
        let v := p - 1 - s
        let Tr := 2 * (s / 3) ^ (3 / 2 : ℝ)
        max (1 + v) (1 - v / 2 + Real.sqrt (3 * (Tr ^ 2 - v ^ 2)) / 2) ≤ val m0 := by
      dsimp only
      set v := p - 1 - s
      set Tr := 2 * (s / 3) ^ (3 / 2 : ℝ)
      have hrad_nn : 0 ≤ rad := le_max_left _ _
      have hT_nn : 0 ≤ Tr := by dsimp only [Tr]; have := hcond.hs0; positivity
      have hh_nn : 0 ≤ val hZ := Fixed.val_nonneg.mpr (le_max_left _ _)
      have h3sq : 3 * (Tr ^ 2 - v ^ 2) ≤ ((3 * rad : ℤ) : ℝ) / (U : ℝ) ^ 2 := by
        have hv2 : val hZ ^ 2 ≤ v ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hh_nn]; exact hh_le_abs)
        have hT2 : Tr ^ 2 ≤ val T ^ 2 := by nlinarith
        have hmax : ((T * T - hZ * hZ : ℤ) : ℝ) ≤ (rad : ℝ) := by exact_mod_cast le_max_right 0 (T * T - hZ * hZ)
        have hsub : val T ^ 2 - val hZ ^ 2 = ((T * T - hZ * hZ : ℤ) : ℝ) / (U : ℝ) ^ 2 := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
        have h1 : 3 * (Tr ^ 2 - v ^ 2) ≤ 3 * ((rad : ℝ) / (U : ℝ) ^ 2) := by
          have := div_le_div_of_nonneg_right hmax (by positivity : (0 : ℝ) ≤ (U : ℝ) ^ 2)
          linarith
        refine h1.trans_eq ?_; push_cast; ring
      have hrt : Real.sqrt (3 * (Tr ^ 2 - v ^ 2)) ≤ val (isqrtZ (3 * rad) + 1) :=
        sqrt_le_val_isqrtZ_add_one (by omega) h3sq
      have hbr1 : 1 + v ≤ val (U + wHi) := by
        have : val (U + wHi) = 1 + val wHi := by rw [← val_U]; unfold val; push_cast; ring
        linarith
      have hbr2 : 1 - v / 2 + Real.sqrt (3 * (Tr ^ 2 - v ^ 2)) / 2 ≤
          val (U - vLo / 2 + isqrtZ (3 * rad) / 2 + 1) := by
        have hv2 : val (vLo / 2) ≤ val vLo / 2 := by simpa using val_floor_div_le vLo (by norm_num : (0 : ℤ) < 2)
        have hs_int : isqrtZ (3 * rad) + 1 ≤ 2 * (isqrtZ (3 * rad) / 2 + 1) := by omega
        have hs_r : val (isqrtZ (3 * rad) + 1) / 2 ≤ val (isqrtZ (3 * rad) / 2 + 1) := by
          have h1 : val (isqrtZ (3 * rad) + 1) ≤ val (2 * (isqrtZ (3 * rad) / 2 + 1)) := Fixed.val_le.mpr hs_int
          have h2 : val (2 * (isqrtZ (3 * rad) / 2 + 1)) = 2 * val (isqrtZ (3 * rad) / 2 + 1) := by
            unfold val; push_cast; ring
          linarith
        have hveq : val (U - vLo / 2 + isqrtZ (3 * rad) / 2 + 1) =
            1 - val (vLo / 2) + val (isqrtZ (3 * rad) / 2 + 1) := by
          rw [← val_U]; unfold val; push_cast; ring
        linarith
      exact max_le (hbr1.trans (Fixed.val_le.mpr (le_max_left _ _)))
        (hbr2.trans (Fixed.val_le.mpr (le_max_right _ _)))
    -- Bound m ≤ val mZ
    have hm_le : m ≤ val mZ := by
      dsimp only [mZ]
      have hm_q : m ≤ val qHi := hcond.hmp.trans hp_le_qHi
      have hM0_nn : 0 ≤ max (1 + (p - 1 - s))
          (1 - (p - 1 - s) / 2 + Real.sqrt (3 * ((2 * (s / 3) ^ (3 / 2 : ℝ)) ^ 2 - (p - 1 - s) ^ 2)) / 2) := by
        have : 0 ≤ 1 + (p - 1 - s) := by linarith [hcond.hp_ge_2s, hcond.hs0]
        exact this.trans (le_max_left _ _)
      have hm_m1 : m ≤ val m1 := by
        have h5 := (hcond.hm_pow).trans (min_le_left _ _)
        have hp_pos : 0 < p := by linarith [hcond.hp1]
        have h1 : m ≤ (max (1 + (p - 1 - s))
            (1 - (p - 1 - s) / 2 + Real.sqrt (3 * ((2 * (s / 3) ^ (3 / 2 : ℝ)) ^ 2 - (p - 1 - s) ^ 2)) / 2)) ^ (4 / 5 : ℝ) *
            p ^ (1 / 5 : ℝ) := by
          have hpow : (m ^ 5) ^ (1 / 5 : ℝ) ≤ (max (1 + (p - 1 - s))
              (1 - (p - 1 - s) / 2 + Real.sqrt (3 * ((2 * (s / 3) ^ (3 / 2 : ℝ)) ^ 2 - (p - 1 - s) ^ 2)) / 2) ^ 4 * p) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow (pow_nonneg hcond.hm0 5) h5 (by norm_num)
          rw [← Real.rpow_natCast m 5, ← Real.rpow_mul hcond.hm0] at hpow
          rw [Real.mul_rpow (pow_nonneg hM0_nn 4) hp_pos.le, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hM0_nn] at hpow
          norm_num at hpow ⊢; exact hpow
        have h2 : _ ≤ val m0 ^ (4 / 5 : ℝ) * val qHi ^ (1 / 5 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow hM0_nn hM0_le (by norm_num))
            (Real.rpow_le_rpow hp_pos.le hp_le_qHi (by norm_num)) (by positivity) (Real.rpow_nonneg (hM0_nn.trans hM0_le) _)
        have h3 : val m0 ^ (4 / 5 : ℝ) ≤ val (rpowHi m0 4 5) := by
          simpa using rpowHi_sound hm0_pos (by norm_num : (0 : ℤ) < 5) harg1
        have hq_pos : 0 < qHi := (Fixed.val_pos.mp (hp_pos.trans_le hp_le_qHi))
        have h4 : val qHi ^ (1 / 5 : ℝ) ≤ val (rpowHi qHi 1 5) := by
          simpa using rpowHi_sound hq_pos (by norm_num : (0 : ℤ) < 5) harg2
        exact (h1.trans h2).trans ((mul_le_mul h3 h4 (Real.rpow_nonneg (hp_pos.le.trans hp_le_qHi) _) ((Real.rpow_nonneg (hM0_nn.trans hM0_le) _).trans h3)).trans (le_val_up _ _))
      have hm_m2 : m ≤ val m2 := by
        have h5 := (hcond.hm_pow).trans (min_le_right _ _)
        have h5' : m ^ 5 ≤ val m0 ^ 5 + val s1 ^ 5 := by
          have ha := pow_le_pow_left₀ hM0_nn hM0_le 5
          have hb := pow_le_pow_left₀ hcond.hs0 hs1 5
          linarith
        have h5'' : m ^ 5 ≤ val m2Arg := by
          have heq : val m0 ^ 5 + val s1 ^ 5 = val (m0 ^ 5 + s1 ^ 5) / (U ^ 4 : ℤ) := by
            unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
          exact h5'.trans (heq.le.trans (le_val_ceilDiv (m0 ^ 5 + s1 ^ 5) (pow_pos Fixed.unit_z 4)))
        have h1 : m ≤ val m2Arg ^ (1 / 5 : ℝ) := by
          have hp := Real.rpow_le_rpow (pow_nonneg hcond.hm0 5) h5'' (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast m 5, ← Real.rpow_mul hcond.hm0] at hp
          norm_num at hp; exact hp
        exact h1.trans (by simpa using rpowHi_sound hm2A_pos (by norm_num : (0 : ℤ) < 5) harg3)
      exact le_min hm_q (le_min hm_m1 hm_m2) |> fun h => by
        rcases le_total qHi (min m1 m2) with h1 | h1
        · rw [min_eq_left h1]; exact hm_q
        · rw [min_eq_right h1]
          rcases le_total m1 m2 with h2 | h2
          · rw [min_eq_left h2]; exact hm_m1
          · rw [min_eq_right h2]; exact hm_m2
    -- Bound b ≥ val bZ
    have hb_ge : val bZ ≤ b := by
      have h1 : val (rpowLo (U + s0) 2 3) ≤ (val (U + s0)) ^ (2 / 3 : ℝ) := by
        simpa using rpowLo_sound (num := 2) (by omega : 0 < U + s0) (by norm_num : (0 : ℤ) < 3)
      have h2 : val (U + s0) = 1 + val s0 := by rw [← val_U]; unfold val; push_cast; ring
      have h3 : (1 + val s0) ^ (2 / 3 : ℝ) ≤ (1 + s) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by have := Fixed.val_pos.mpr hs0_pos; positivity) (by linarith) (by norm_num)
      have hveq : val bZ = val (rpowLo (U + s0) 2 3) - 1 := by
        dsimp only [bZ]; rw [← val_U]; unfold val; push_cast; ring
      rw [h2] at h1
      linarith [hcond.hb_ge]
    -- Bound M_r, B_r, f_r
    have hp_pos : 0 < p := by linarith [hcond.hp1]
    have hM_le : m ^ 2 / p ^ (2 / 5 : ℝ) ≤ val MZ := by
      have hpPow_le : val pPow ≤ p ^ (2 / 5 : ℝ) :=
        (show val pPow ≤ val pLo ^ (2 / 5 : ℝ) by simpa [pPow] using rpowLo_sound (num := 2) (by have := u_pos_z; omega : 0 < pLo) (by norm_num : (0 : ℤ) < 5)).trans
          (Real.rpow_le_rpow (Fixed.val_pos.mpr (by have := u_pos_z; omega)).le hpLo_le (by norm_num))
      have h1 : m ^ 2 / p ^ (2 / 5 : ℝ) ≤ val mZ ^ 2 / val pPow :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hcond.hm0 hm_le 2) (Fixed.val_pos.mpr hpPow_pos) hpPow_le
      have h2 : val mZ ^ 2 / val pPow = val (mZ * mZ) / (pPow : ℤ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (pPow : ℝ) ≠ 0 by exact_mod_cast hpPow_pos.ne')]
      exact h1.trans (h2.le.trans (le_val_ceilDiv (mZ * mZ) hpPow_pos))
    have hB_le : (4 : ℝ) ^ (-37 / 250 : ℝ) * p ^ (4 / 15 : ℝ) ≤ val BZ := by
      have hfac : (4 : ℝ) ^ (-37 / 250 : ℝ) ≤ val factor := by
        have h4 : val (4 * U) = 4 := by rw [show val (4 * U) = 4 * val U by unfold val; push_cast; ring, val_U, mul_one]
        have h := rpowHi_sound (by have := u_pos_z; omega : 0 < 4 * U) (by norm_num : (0 : ℤ) < 250) harg4
        rw [h4] at h; simpa using h
      have hp4 : p ^ (4 / 15 : ℝ) ≤ val (rpowHi qHi 4 15) :=
        (Real.rpow_le_rpow hp_pos.le hp_le_qHi (by norm_num)).trans
          (by simpa using rpowHi_sound (by omega : 0 < qHi) (by norm_num : (0 : ℤ) < 15) harg5)
      exact (mul_le_mul hfac hp4 (by positivity) (le_trans (by positivity) hfac)).trans (le_val_up _ _)
    have hf_le : m / p ≤ val fZ := by
      have h1 : m / p ≤ 1 := (div_le_one hp_pos).mpr hcond.hmp
      have h2 : m / p ≤ val (ceilDiv (mZ * U) pLo) := by
        have ha : m / p ≤ val mZ / val pLo :=
          div_le_div₀ (Fixed.val_nonneg.mpr hm_nn) hm_le (Fixed.val_pos.mpr (by omega)) hpLo_le
        have hb : val mZ / val pLo = val (mZ * U) / (pLo : ℤ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (pLo : ℝ) ≠ 0 by exact_mod_cast (show 0 < pLo by omega).ne')]
        exact ha.trans (hb.le.trans (le_val_ceilDiv (mZ * U) (by omega)))
      dsimp only [fZ]
      rcases le_total U (ceilDiv (mZ * U) pLo) with h | h
      · rw [min_eq_left h, val_U]; exact h1
      · rw [min_eq_right h]; exact h2
    -- Tail for x ≥ 40: M_r ≤ 36, B_r ≤ 2 (since 4^(-37/250) < 1, 6^(4/15) < 2), e ≤ r ≤ x, so 36 + 2*x^2 ≤ 4*x^2!
    refine r11LeafCommon_sound hleaf (by positivity) (by positivity) (div_nonneg hcond.hm0 hp_pos.le) hcond.hb0
      hM_le hB_le hf_le hb_ge hM_nn hB_nn hf_nn hb_nn hx hbr ?_
    intro hx40
    have hM36 : m ^ 2 / p ^ (2 / 5 : ℝ) ≤ 36 := by
      have hp1 : (1 : ℝ) ≤ p ^ (2 / 5 : ℝ) := Real.one_le_rpow hcond.hp1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hcond.hm0, hcond.hmp, hcond.hp6]
    have hB2 : (4 : ℝ) ^ (-37 / 250 : ℝ) * p ^ (4 / 15 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ^ (-37 / 250 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have hp2' : p ^ (4 / 15 : ℝ) ≤ 2 := by
        have h1 : (p ^ (4 / 15 : ℝ)) ^ 15 ≤ 2 ^ 15 := by
          rw [← Real.rpow_natCast _ 15, ← Real.rpow_mul hp_pos.le]
          norm_num
          have : p ^ 4 ≤ 6 ^ 4 := pow_le_pow_left₀ hp_pos.le hcond.hp6 4
          norm_num at this; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 15 ≠ 0) (by norm_num) h1
      nlinarith [Real.rpow_nonneg hp_pos.le (4 / 15 : ℝ)]
    have hr_le_x : Balance.radius x ≤ x := by
      unfold Balance.radius; rw [div_le_iff₀ (by linarith)]; nlinarith
    have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
    have he2 : (Balance.radius x - b) ^ 2 ≤ x ^ 2 := by nlinarith [hcond.hb0]
    nlinarith

set_option maxHeartbeats 1800000 in
theorem checkRowTree3_sound {s0 s1 p0 p1 : ℤ} {t : RowTree}
    (ht : checkRowTree3 s0 s1 p0 p1 t = true)
    {s p m b x : ℝ} (hs0 : val s0 ≤ s) (hs1 : s ≤ val s1) (hp0 : val p0 ≤ p) (hp1 : p ≤ val p1)
    (hcond : CubicDiagCond s p m b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R11CubicGoal p m b x := by
  induction t generalizing s0 s1 p0 p1 with
  | splitS mid l r ihl ihr =>
    simp only [checkRowTree3, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases le_total s (val mid) with hle | hge
    · exact ihl ht.1.2 hs0 hle hp0 hp1
    · exact ihr ht.2 hge hs1 hp0 hp1
  | splitP mid l r ihl ihr =>
    simp only [checkRowTree3, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases le_total p (val mid) with hle | hge
    · exact ihl ht.1.2 hs0 hs1 hp0 hle
    · exact ihr ht.2 hs0 hs1 hge hp1
  | empty | easy | segs _ _ =>
    exact checkRowLeaf3_sound (by simpa only [checkRowTree3] using ht) hs0 hs1 hp0 hp1 hcond hx hbr

/-- Analytic origin bound for cubic `(r11)` on `0 ≤ s ≤ 1/256`. -/
theorem r11_cubic_origin {s p m b x : ℝ} (hs1 : s ≤ 1 / 256)
    (hcond : CubicDiagCond s p m b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R11CubicGoal p m b x := by
  refine ⟨0, le_rfl, ?_⟩
  simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul]
  have hs0 := hcond.hs0
  -- 1. T = 2*(s/3)^(3/2) ≤ 0.025 * s (in fact T^2 = 4*s^3/27 ≤ (0.025*s)^2 since 4*s/27 ≤ 4/(27*256) < 0.000625)
  set T := 2 * (s / 3) ^ (3 / 2 : ℝ)
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have hT_le : T ≤ 25 / 1000 * s := by
    apply le_of_sq_le_sq _ (by linarith)
    dsimp only [T]; rw [mul_pow, rpow_three_halves_sq (by linarith)]
    have : s ^ 3 = s * s ^ 2 := by ring
    nlinarith [sq_nonneg s]
  -- 2. p ≥ 1 + s - T ≥ 1 + 0.95*s and p ≤ 1 + s + T ≤ 1 + 1.05*s ≤ 1.01
  set v := p - 1 - s
  have hv_le : |v| ≤ T := hcond.hv_abs
  have hv_lo : -T ≤ v := (abs_le.mp hv_le).1
  have hv_hi : v ≤ T := (abs_le.mp hv_le).2
  have hp_lo : 1 + 95 / 100 * s ≤ p := by linarith
  have hp_hi : p ≤ 1 + 105 / 100 * s := by linarith
  have hp_101 : p ≤ 101 / 100 := by linarith
  -- 3. M0 ≤ 1 + 0.04 * s (since 1 + v ≤ 1 + 0.025*s, and 1 - v/2 + √3/2*T ≤ 1 + (1/2 + 0.87)*0.025*s ≤ 1 + 0.035*s)
  set M0 := max (1 + v) (1 - v / 2 + Real.sqrt (3 * (T ^ 2 - v ^ 2)) / 2)
  have hM0_le : M0 ≤ 1 + 4 / 100 * s := by
    have h1 : 1 + v ≤ 1 + 4 / 100 * s := by linarith
    have h2 : Real.sqrt (3 * (T ^ 2 - v ^ 2)) ≤ 2 * T := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith [sq_nonneg v]⟩
    have h3 : 1 - v / 2 + Real.sqrt (3 * (T ^ 2 - v ^ 2)) / 2 ≤ 1 + 4 / 100 * s := by linarith
    exact max_le h1 h3
  have hM0_nn : 0 ≤ M0 := (by linarith : (0 : ℝ) ≤ 1 + v).trans (le_max_left _ _)
  -- The second fifth-power bound controls the diagonal contribution near zero.
  have hm5_le_p : m ^ 5 ≤ p := by
    have h5 := (hcond.hm_pow).trans (min_le_right _ _)
    have hM5 : M0 ^ 5 ≤ (1 + 4 / 100 * s) ^ 5 := pow_le_pow_left₀ hM0_nn hM0_le 5
    have hpoly : (1 + 4 / 100 * s) ^ 5 + s ^ 5 ≤ 1 + 95 / 100 * s := by
      have hs2 : s ^ 2 ≤ s / 256 := by nlinarith
      have hs3 : s ^ 3 ≤ s / 256 := by nlinarith
      have hs4 : s ^ 4 ≤ s / 256 := by nlinarith
      have hs5 : s ^ 5 ≤ s / 256 := by nlinarith
      nlinarith
    linarith
  have hM_le1 : m ^ 2 / p ^ (2 / 5 : ℝ) ≤ 1 := by
    have hp_pos : 0 < p := by linarith [hcond.hp1]
    rw [div_le_one (by positivity)]
    have hpow : (m ^ 2) ^ 5 ≤ (p ^ (2 / 5 : ℝ)) ^ 5 := by
      rw [← pow_mul, show 2 * 5 = 5 * 2 by rfl, pow_mul, ← Real.rpow_natCast (p ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hp_pos.le]
      norm_num
      exact pow_le_pow_left₀ (pow_nonneg hcond.hm0 5) hm5_le_p 2
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
  -- 5. B = 4^(-37/250) * p^(4/15) ≤ 4^(-37/250) * (101/100)^(4/15) ≤ 82/100 (since (82/100)^750 * 4^111 ≥ (101/100)^200)
  have hB_le : (4 : ℝ) ^ (-37 / 250 : ℝ) * p ^ (4 / 15 : ℝ) ≤ 82 / 100 := by
    have hp_pos : 0 < p := by linarith [hcond.hp1]
    have hle : (4 : ℝ) ^ (-37 / 250 : ℝ) * p ^ (4 / 15 : ℝ) ≤
        (4 : ℝ) ^ (-37 / 250 : ℝ) * (101 / 100 : ℝ) ^ (4 / 15 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp_pos.le hp_101 (by norm_num)) (by positivity)
    refine hle.trans ?_
    have h1 : (4 : ℝ) ^ (-37 / 250 : ℝ) ≤ val (rpowHi (4 * U) (-37) 250) := by
      have h4 : val (4 * U) = 4 := by rw [show val (4 * U) = 4 * val U by unfold val; push_cast; ring, val_U, mul_one]
      have h := rpowHi_sound (num := -37) (by have := u_pos_z; omega : 0 < 4 * U) (by norm_num : (0 : ℤ) < 250) (by decide +kernel)
      rw [h4] at h; simpa using h
    have h2 : (101 / 100 : ℝ) ^ (4 / 15 : ℝ) ≤ val (rpowHi (101 * U / 100) 4 15) := by
      have hc : val (101 * U / 100) = 101 / 100 := by unfold val; norm_num [U, Fixed.unit]
      have h := rpowHi_sound (num := 4) (by decide : 0 < 101 * U / 100) (by norm_num : (0 : ℤ) < 15) (by decide +kernel)
      rw [hc] at h; simpa using h
    have h3 : up (rpowHi (4 * U) (-37) 250) (rpowHi (101 * U / 100) 4 15) ≤ 82 * U / 100 := by decide +kernel
    have h4 : val (up (rpowHi (4 * U) (-37) 250) (rpowHi (101 * U / 100) 4 15)) ≤ 82 / 100 :=
      (Fixed.val_le.mpr h3).trans (by unfold val; norm_num [U, Fixed.unit])
    exact ((mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)).trans (le_val_up _ _)).trans h4
  have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
  have he2 : (Balance.radius x - b) ^ 2 ≤ Balance.radius x ^ 2 := by nlinarith [hcond.hb0]
  have hrc := rcoerce hx
  have hp_pos : 0 < p := by linarith [hcond.hp1]
  nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (-37 / 250 : ℝ) * p ^ (4 / 15 : ℝ) by positivity]

end CubicSoundness

section QuarticSoundness

private lemma quartic_t_bound {s : ℝ} {s1 : ℤ} (hs0 : 0 ≤ s) (hs1 : s ≤ val s1) (hs1_nn : 0 ≤ s1) :
    (2 * s / 3) ^ (3 / 2 : ℝ) ≤ val (isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) := by
  set c := ceilDiv (8 * s1 ^ 3) (27 * U)
  have hc_nn : 0 ≤ c := by dsimp only [c]; unfold ceilDiv; exact Int.ediv_nonneg (by have := u_pos_z; have := pow_nonneg hs1_nn 3; omega) (by have := u_pos_z; omega)
  have hsq : ((2 * s / 3) ^ (3 / 2 : ℝ)) ^ 2 ≤ (c : ℝ) / (U : ℝ) ^ 2 := by
    rw [rpow_three_halves_sq (by linarith)]
    have h1 : (2 * s / 3) ^ 3 ≤ (2 * val s1 / 3) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : (2 * val s1 / 3) ^ 3 = ((8 * s1 ^ 3 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) / (U : ℝ) ^ 2 := by
      unfold val; push_cast; field_simp [Fixed.unit_pos.ne']; ring
    have h3 : ((8 * s1 ^ 3 : ℤ) : ℝ) / ((27 * U : ℤ) : ℝ) ≤ (c : ℝ) :=
      int_le_ceilDiv (8 * s1 ^ 3) (by have := u_pos_z; omega)
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right h3 (by positivity)))
  have hnn : 0 ≤ (2 * s / 3) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [← Real.sqrt_sq hnn]
  exact sqrt_le_val_isqrtZ_add_one hc_nn hsq

/-- Monotonicity of `μ ↦ μ * exp(-v * (log μ - (μ - 1)/μ))` on `[1, ∞)` for `0 ≤ v ≤ 1`. -/
lemma mu_exp_mono {v μ1 μ2 : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (h1 : 1 ≤ μ1) (h12 : μ1 ≤ μ2) :
    μ1 * exp (-v * (log μ1 - (μ1 - 1) / μ1)) ≤ μ2 * exp (-v * (log μ2 - (μ2 - 1) / μ2)) := by
  let g : ℝ → ℝ := fun u => u * exp (-v * (log u - (u - 1) / u))
  have hdg : ∀ u ∈ Set.Icc μ1 μ2,
      HasDerivAt g (exp (-v * (log u - (u - 1) / u)) * (1 - v * (1 - 1 / u))) u := fun u hu => by
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu.1
    have hsub : HasDerivAt (fun t => log t - (t - 1) / t) (1 / u - 1 / u ^ 2) u := by
      have h1' : HasDerivAt (fun t => (t - 1) / t) (1 / u ^ 2) u := by
        have h := ((hasDerivAt_id' u).sub_const 1).div (hasDerivAt_id' u) hu0.ne'
        convert h using 1; field_simp [hu0.ne']; ring
      rw [one_div u]; exact (Real.hasDerivAt_log hu0.ne').sub h1'
    have hexp := (hsub.const_mul (-v)).exp
    have hprod := (hasDerivAt_id' u).mul hexp
    convert hprod using 1
    field_simp [hu0.ne']; ring
  have hmono : MonotoneOn g (Set.Icc μ1 μ2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hdg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdg u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hdg u (interior_subset hu)).deriv]
        have hu1 : 1 ≤ u := h1.trans (interior_subset hu).1
        have hinv : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr hu1
        have hinv0 : 0 < 1 / u := by positivity
        exact mul_nonneg (Real.exp_pos _).le (by nlinarith))
  exact hmono ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12

lemma log_sub_one_sub_inv_nonneg {μ : ℝ} (hμ : 1 ≤ μ) : 0 ≤ log μ - (μ - 1) / μ := by
  have hμ0 : 0 < μ := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hμ0
  have heq : (μ - 1) / μ = 1 - μ⁻¹ := by field_simp [hμ0.ne']
  linarith

set_option maxHeartbeats 1800000 in
private theorem checkRowLeaf4_sound {s0 s1 p0 p1 : ℤ} {t : RowTree}
    (ht : checkRowLeaf4 s0 s1 p0 p1 t = true)
    {s p d V m b x : ℝ} (hs0 : val s0 ≤ s) (hs1 : s ≤ val s1) (hp0 : val p0 ≤ p) (hp1 : p ≤ val p1)
    (hcond : QuarticDiagCond s p d V m b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R11QuarticGoal p m b x := by
  unfold checkRowLeaf4 at ht
  dsimp only at ht
  set pLo := max p0 (U + s0 / 3)
  set qHi := min p1 (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U) + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1)
  have hs1_nn : 0 ≤ s1 := Fixed.val_nonneg.mp (hcond.hs0.trans hs1)
  have hpLo_le : val pLo ≤ p := by
    dsimp only [pLo]
    have h2 : val (U + s0 / 3) ≤ p := by
      have h1 : val (s0 / 3) ≤ val s0 / 3 := by simpa using val_floor_div_le s0 (by norm_num : (0 : ℤ) < 3)
      have hveq : val (U + s0 / 3) = 1 + val (s0 / 3) := by rw [← val_U]; unfold val; push_cast; ring
      linarith [hcond.hp_lo1]
    rcases le_total p0 (U + s0 / 3) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact hp0
  have hp_le_qHi : p ≤ val qHi := by
    dsimp only [qHi]
    have ht_le := quartic_t_bound hcond.hs0 hs1 hs1_nn
    have hmu_le : (1 + s / 2) ^ 2 ≤ val (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U)) := by
      have h1 : (1 + s / 2) ^ 2 ≤ (1 + val s1 / 2) ^ 2 := by nlinarith [hcond.hs0]
      have h2 : (1 + val s1 / 2) ^ 2 = val ((2 * U + s1) * (2 * U + s1)) / ((4 * U : ℤ) : ℝ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne']; ring
      exact h1.trans (h2.le.trans (le_val_ceilDiv _ (by have := u_pos_z; omega)))
    have h2 : p ≤ val (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U) + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) := by
      have hveq : val (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U) + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) =
          val (ceilDiv ((2 * U + s1) * (2 * U + s1)) (4 * U)) + val (isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) := by
        unfold val; push_cast; ring
      linarith [hcond.hp_hi, hcond.hV0]
    rcases le_total p1 _ with h | h
    · rw [min_eq_left h]; exact hp1
    · rw [min_eq_right h]; exact h2
  split_ifs at ht with hqp
  · exfalso
    have : val qHi < val pLo := Fixed.val_lt.mpr hqp
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨hs0_pos, hs1_le, hUp, hq24, hdK_pos, hDhi_nn, hDhi_q, hmP_pos, hpPow_pos, harg_nn,
      hm_nn, hb_nn, hM_nn, hB_nn, hf_nn, ha1, ha2, ha3, ha4, ha5⟩, hleaf⟩ := ht
    set mu := U + s0 / 2
    set VZ := min U (min (ceilDiv (U * U) s0) (ceilDiv ((6 * U - s0) * U * U) (s0 * s0)))
    set arg := ceilDiv (VZ * (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu)) U
    set bZ := max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg)) - U
    set dK := min (4 * U) (min (U + ceilDiv (s1 * s1) (4 * U))
        (min (U + ceilDiv s1 2) (ceilDiv (qHi + U + 4 * (isqrtZ (qHi * U) + 1)) 6)))
    set mK := up (rpowHi dK 4 5) (rpowHi qHi 1 5)
    set Dhi := min (U - s0 / 6) (U - s0 + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1 + ceilDiv (s1 * s1) (4 * U))
    set mPArg := ceilDiv ((qHi + Dhi) ^ 5 + (qHi - Dhi) ^ 5) (32 * U ^ 4)
    set mP := rpowHi mPArg 1 5
    set mZ := min qHi (max mK mP)
    set pPow := rpowLo pLo 4 5
    set c33 := ceilDiv (33 * U) 32
    set factor := up (rpowHi c33 1 5) (rpowHi (5 * U) (-37) 125)
    set MZ := ceilDiv (mZ * mZ) pPow
    set BZ := up factor (rpowHi qHi 1 5)
    set fZ := min U (ceilDiv (mZ * U) pLo)
    have hs_pos : 0 < s := (Fixed.val_pos.mpr hs0_pos).trans_le hs0
    have hp_pos : 0 < p := by linarith [hcond.hp1]
    -- Bound b ≥ val bZ
    have hb_ge : val bZ ≤ b := by
      have hb1 : val (isqrtZ ((U + s0) * U)) ≤ 1 + b := by
        have h1 : (((U + s0) * U : ℤ) : ℝ) / (U : ℝ) ^ 2 ≤ 1 + s := by
          have heq : (((U + s0) * U : ℤ) : ℝ) / (U : ℝ) ^ 2 = 1 + val s0 := by
            unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
          linarith
        exact (val_isqrtZ_le_sqrt (by have := u_pos_z; nlinarith) h1).trans hcond.hb_ge1
      have hb2 : val (dn mu (expNegLo arg)) ≤ 1 + b := by
        have hmu_le : val mu ≤ 1 + s / 2 := by
          have h1 : val (s0 / 2) ≤ val s0 / 2 := by simpa using val_floor_div_le s0 (by norm_num : (0 : ℤ) < 2)
          have hveq : val mu = 1 + val (s0 / 2) := by dsimp only [mu]; rw [← val_U]; unfold val; push_cast; ring
          linarith
        have hmu_ge1 : 1 ≤ val mu := by
          have hnn : 0 ≤ s0 / 2 := Int.ediv_nonneg hs0_pos.le (by norm_num)
          have hveq : val mu = 1 + val (s0 / 2) := by dsimp only [mu]; rw [← val_U]; unfold val; push_cast; ring
          linarith [Fixed.val_nonneg.mpr hnn]
        have hv0 : 0 ≤ V / s ^ 2 := div_nonneg hcond.hV0 (sq_nonneg s)
        have hv1 : V / s ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hs_pos)).mpr hcond.hV_hi1
        have hv_le_VZ : V / s ^ 2 ≤ val VZ := by
          have hv_1 : V / s ^ 2 ≤ val U := val_U.symm ▸ hv1
          have hv_2 : V / s ^ 2 ≤ val (ceilDiv (U * U) s0) := by
            have h1 : V / s ^ 2 ≤ 1 / s := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]; nlinarith [hcond.hV_hi2]
            have h2 : 1 / s ≤ 1 / val s0 := one_div_le_one_div_of_le (Fixed.val_pos.mpr hs0_pos) hs0
            have h3 : 1 / val s0 = val (U * U) / (s0 : ℤ) := by
              unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (s0 : ℝ) ≠ 0 by exact_mod_cast hs0_pos.ne')]
            exact (h1.trans h2).trans (h3.le.trans (le_val_ceilDiv (U * U) hs0_pos))
          have hv_3 : V / s ^ 2 ≤ val (ceilDiv ((6 * U - s0) * U * U) (s0 * s0)) := by
            have h1 : V / s ^ 2 ≤ (6 - s) / s ^ 2 := div_le_div_of_nonneg_right hcond.hV_hi3 (sq_nonneg s)
            have h2 : (6 - s) / s ^ 2 ≤ (6 - val s0) / val s0 ^ 2 := by
              have hs0_r := Fixed.val_pos.mpr hs0_pos
              rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (sq_pos_of_pos hs0_r)]
              have hfac : 0 ≤ (s - val s0) * (6 * (s + val s0) - s * val s0) :=
                mul_nonneg (by linarith) (by nlinarith [hcond.hs1])
              nlinarith
            have h3 : (6 - val s0) / val s0 ^ 2 = val ((6 * U - s0) * U * U) / ((s0 * s0 : ℤ) : ℝ) := by
              unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (s0 : ℝ) ≠ 0 by exact_mod_cast hs0_pos.ne')]
            exact (h1.trans h2).trans (h3.le.trans (le_val_ceilDiv _ (mul_pos hs0_pos hs0_pos)))
          dsimp only [VZ]
          rcases le_total U (min (ceilDiv (U * U) s0) (ceilDiv ((6 * U - s0) * U * U) (s0 * s0))) with h1 | h1
          · rw [min_eq_left h1]; exact hv_1
          · rw [min_eq_right h1]
            rcases le_total (ceilDiv (U * U) s0) (ceilDiv ((6 * U - s0) * U * U) (s0 * s0)) with h2 | h2
            · rw [min_eq_left h2]; exact hv_2
            · rw [min_eq_right h2]; exact hv_3
        have hmu_pos : 0 < mu := by dsimp only [mu]; have := u_pos_z; omega
        have hterm_le : log (val mu) - (val mu - 1) / val mu ≤
            val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) := by
          have hfl := (fastLog_val_sound hmu_pos).2
          have hinv : 1 / val mu ≤ val (ceilDiv (U * U) mu) := by
            have heq : 1 / val mu = val (U * U) / (mu : ℤ) := by
              unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (mu : ℝ) ≠ 0 by exact_mod_cast hmu_pos.ne')]
            exact heq.le.trans (le_val_ceilDiv (U * U) hmu_pos)
          have hsub_eq : (val mu - 1) / val mu = 1 - 1 / val mu := by field_simp [(by linarith : val mu ≠ 0)]
          have hveq : val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) =
              val (fastLogHi mu.toNat U.toNat) - 1 + val (ceilDiv (U * U) mu) := by
            rw [← val_U]; unfold val; push_cast; ring
          linarith
        have harg_ge : (V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu) ≤ val arg := by
          have h1 : (V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu) ≤
              val VZ * val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) :=
            mul_le_mul hv_le_VZ hterm_le (log_sub_one_sub_inv_nonneg hmu_ge1) (hv0.trans hv_le_VZ)
          have h2 : val VZ * val (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu) =
              val (VZ * (fastLogHi mu.toNat U.toNat - U + ceilDiv (U * U) mu)) / (U : ℤ) := by
            unfold val; push_cast; ring
          exact h1.trans (h2.le.trans (le_val_ceilDiv _ Fixed.unit_z))
        have hexp_le : val (expNegLo arg) ≤ exp (-(V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu)) := by
          have h := (expNeg_sound harg_nn).1
          refine h.trans (Real.exp_le_exp.mpr (by linarith))
        have hexp_nn : 0 ≤ val (expNegLo arg) := by
          have h0 := expLo_nonneg (-arg); unfold expLo at h0
          rw [ite_eq_left (by omega), neg_neg] at h0; exact Fixed.val_nonneg.mpr h0
        calc val (dn mu (expNegLo arg))
            ≤ val mu * val (expNegLo arg) := val_dn_le _ _
          _ ≤ val mu * exp (-(V / s ^ 2) * (log (val mu) - (val mu - 1) / val mu)) :=
              mul_le_mul_of_nonneg_left hexp_le (by linarith)
          _ ≤ (1 + s / 2) * exp (-(V / s ^ 2) * (log (1 + s / 2) - (1 + s / 2 - 1) / (1 + s / 2))) :=
              mu_exp_mono hv0 hv1 hmu_ge1 hmu_le
          _ ≤ 1 + b := hcond.hb_ge2 hs_pos
      have hveq : val bZ = val (max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg))) - 1 := by
        dsimp only [bZ]; rw [← val_U]; unfold val; push_cast; ring
      have hmax : val (max (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg))) ≤ 1 + b := by
        rcases le_total (isqrtZ ((U + s0) * U)) (dn mu (expNegLo arg)) with h | h
        · rw [max_eq_right h]; exact hb2
        · rw [max_eq_left h]; exact hb1
      linarith
    -- Bound m ≤ val mZ
    have hm_le : m ≤ val mZ := by
      have hm_q : m ≤ val qHi := hcond.hmp.trans hp_le_qHi
      have hm_max : m ≤ val (max mK mP) := by
        rcases hcond.hm_bound with hK | hP
        · -- Klein case: m ≤ val mK
          have hMklein_le : min (min 4 (1 + s ^ 2 / 4)) (min (1 + s / 2) ((p + 1 + 4 * Real.sqrt p) / 6)) ≤ val dK := by
            have h1 : (4 : ℝ) ≤ val (4 * U) := by rw [show val (4 * U) = 4 * val U by unfold val; push_cast; ring, val_U, mul_one]
            have h2 : 1 + s ^ 2 / 4 ≤ val (U + ceilDiv (s1 * s1) (4 * U)) := by
              have ha : s ^ 2 / 4 ≤ val s1 ^ 2 / 4 := by nlinarith [hcond.hs0]
              have hb : val s1 ^ 2 / 4 = val (s1 * s1) / ((4 * U : ℤ) : ℝ) := by
                unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
              have hc := le_val_ceilDiv (s1 * s1) (by have := u_pos_z; omega : (0 : ℤ) < 4 * U)
              have hveq : val (U + ceilDiv (s1 * s1) (4 * U)) = 1 + val (ceilDiv (s1 * s1) (4 * U)) := by
                rw [← val_U]; unfold val; push_cast; ring
              linarith
            have h3 : 1 + s / 2 ≤ val (U + ceilDiv s1 2) := by
              have hc : val s1 / 2 ≤ val (ceilDiv s1 2) := by simpa using le_val_ceilDiv s1 (by norm_num : (0 : ℤ) < 2)
              have hveq : val (U + ceilDiv s1 2) = 1 + val (ceilDiv s1 2) := by
                rw [← val_U]; unfold val; push_cast; ring
              linarith
            have h4 : (p + 1 + 4 * Real.sqrt p) / 6 ≤ val (ceilDiv (qHi + U + 4 * (isqrtZ (qHi * U) + 1)) 6) := by
              have hrt : Real.sqrt p ≤ val (isqrtZ (qHi * U) + 1) := by
                refine sqrt_le_val_isqrtZ_add_one (by have := u_pos_z; nlinarith) ?_
                have heq : ((qHi * U : ℤ) : ℝ) / (U : ℝ) ^ 2 = val qHi := by
                  unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
                linarith
              have hveq : val (qHi + U + 4 * (isqrtZ (qHi * U) + 1)) =
                  val qHi + 1 + 4 * val (isqrtZ (qHi * U) + 1) := by
                rw [← val_U]; unfold val; push_cast; ring
              have hc : val (qHi + U + 4 * (isqrtZ (qHi * U) + 1)) / 6 ≤
                  val (ceilDiv (qHi + U + 4 * (isqrtZ (qHi * U) + 1)) 6) := by
                simpa using le_val_ceilDiv (qHi + U + 4 * (isqrtZ (qHi * U) + 1)) (by norm_num : (0 : ℤ) < 6)
              linarith
            dsimp only [dK]
            have hmin_le : ∀ (a b c d : ℝ) (A B C D : ℤ),
                a ≤ val A → b ≤ val B → c ≤ val C → d ≤ val D →
                min (min a b) (min c d) ≤ val (min A (min B (min C D))) := by
              intro a b c d A B C D ha hb hc hd
              rcases le_total A (min B (min C D)) with h | h
              · rw [min_eq_left h]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans ha
              · rw [min_eq_right h]
                rcases le_total B (min C D) with h' | h'
                · rw [min_eq_left h']; exact ((min_le_left _ _).trans (min_le_right _ _)).trans hb
                · rw [min_eq_right h']
                  rcases le_total C D with h'' | h''
                  · rw [min_eq_left h'']; exact ((min_le_right _ _).trans (min_le_left _ _)).trans hc
                  · rw [min_eq_right h'']; exact ((min_le_right _ _).trans (min_le_right _ _)).trans hd
            exact hmin_le _ _ _ _ _ _ _ _ h1 h2 h3 h4
          have hMklein_nn : 0 ≤ min (min 4 (1 + s ^ 2 / 4)) (min (1 + s / 2) ((p + 1 + 4 * Real.sqrt p) / 6)) := by
            refine le_min (le_min (by norm_num) (by positivity)) (le_min (by linarith [hcond.hs0]) (by positivity))
          have h1 : m ≤ (min (min 4 (1 + s ^ 2 / 4)) (min (1 + s / 2) ((p + 1 + 4 * Real.sqrt p) / 6))) ^ (4 / 5 : ℝ) *
              p ^ (1 / 5 : ℝ) := by
            have hp := Real.rpow_le_rpow (pow_nonneg hcond.hm0 5) hK (by norm_num : (0 : ℝ) ≤ 1 / 5)
            rw [← Real.rpow_natCast m 5, ← Real.rpow_mul hcond.hm0] at hp
            norm_num at hp
            rw [Real.mul_rpow (pow_nonneg hMklein_nn 4) hp_pos.le, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hMklein_nn] at hp
            norm_num at hp; exact hp
          have h2 : _ ≤ val dK ^ (4 / 5 : ℝ) * val qHi ^ (1 / 5 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow hMklein_nn hMklein_le (by norm_num))
              (Real.rpow_le_rpow hp_pos.le hp_le_qHi (by norm_num)) (by positivity) (Real.rpow_nonneg (hMklein_nn.trans hMklein_le) _)
          have h3 : val dK ^ (4 / 5 : ℝ) ≤ val (rpowHi dK 4 5) := by
            simpa using rpowHi_sound hdK_pos (by norm_num : (0 : ℤ) < 5) ha1
          have h4 : val qHi ^ (1 / 5 : ℝ) ≤ val (rpowHi qHi 1 5) := by
            simpa using rpowHi_sound (by omega : 0 < qHi) (by norm_num : (0 : ℤ) < 5) ha2
          exact (((h1.trans h2).trans ((mul_le_mul h3 h4 (Real.rpow_nonneg (hp_pos.le.trans hp_le_qHi) _) ((Real.rpow_nonneg (hMklein_nn.trans hMklein_le) _).trans h3)).trans (le_val_up _ _)))).trans
            (Fixed.val_le.mpr (le_max_left _ _))
        · -- Parity case: m ≤ val mP
          have hd_le_Dhi : d ≤ val Dhi := by
            have h1 : d ≤ val (U - s0 / 6) := by
              have ha : val (s0 / 6) ≤ val s0 / 6 := by simpa using val_floor_div_le s0 (by norm_num : (0 : ℤ) < 6)
              have hveq : val (U - s0 / 6) = 1 - val (s0 / 6) := by rw [← val_U]; unfold val; push_cast; ring
              linarith [hcond.hd_hi1]
            have h2 : d ≤ val (U - s0 + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1 + ceilDiv (s1 * s1) (4 * U)) := by
              have ht_le := quartic_t_bound hcond.hs0 hs1 hs1_nn
              have hs2_le : s ^ 2 / 4 ≤ val (ceilDiv (s1 * s1) (4 * U)) := by
                have ha : s ^ 2 / 4 ≤ val s1 ^ 2 / 4 := by nlinarith [hcond.hs0]
                have hb : val s1 ^ 2 / 4 = val (s1 * s1) / ((4 * U : ℤ) : ℝ) := by
                  unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
                exact ha.trans (hb.le.trans (le_val_ceilDiv _ (by have := u_pos_z; omega)))
              have hveq : val (U - s0 + isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1 + ceilDiv (s1 * s1) (4 * U)) =
                  1 - val s0 + val (isqrtZ (ceilDiv (8 * s1 ^ 3) (27 * U)) + 1) + val (ceilDiv (s1 * s1) (4 * U)) := by
                rw [← val_U]; unfold val; push_cast; ring
              linarith [hcond.hd_hi2]
            dsimp only [Dhi]
            rcases le_total (U - s0 / 6) _ with h | h
            · rw [min_eq_left h]; exact h1
            · rw [min_eq_right h]; exact h2
          have hd_le_p : d ≤ p := by linarith [hcond.hd_hi1, hcond.hs0, hcond.hp1]
          -- ((p+d)^5 + (p-d)^5)/32 is increasing in both p ≥ d ≥ 0 and d ≥ 0!
          -- Proof: (p+d)^5 + (p-d)^5 = 2 * (p^5 + 10*p^3*d^2 + 5*p*d^4) — manifestly increasing in p ≥ 0 and d ≥ 0!
          have h5_mono : ((p + d) ^ 5 + (p - d) ^ 5) / 32 ≤ ((val qHi + val Dhi) ^ 5 + (val qHi - val Dhi) ^ 5) / 32 := by
            have hident : ∀ a c : ℝ, (a + c) ^ 5 + (a - c) ^ 5 = 2 * (a ^ 5 + 10 * a ^ 3 * c ^ 2 + 5 * a * c ^ 4) := fun a c => by ring
            rw [hident, hident]
            have hp5 : p ^ 5 ≤ val qHi ^ 5 := pow_le_pow_left₀ hp_pos.le hp_le_qHi 5
            have hp3 : p ^ 3 ≤ val qHi ^ 3 := pow_le_pow_left₀ hp_pos.le hp_le_qHi 3
            have hd2 : d ^ 2 ≤ val Dhi ^ 2 := pow_le_pow_left₀ hcond.hd0 hd_le_Dhi 2
            have hd4 : d ^ 4 ≤ val Dhi ^ 4 := pow_le_pow_left₀ hcond.hd0 hd_le_Dhi 4
            have h32 : p ^ 3 * d ^ 2 ≤ val qHi ^ 3 * val Dhi ^ 2 :=
              mul_le_mul hp3 hd2 (sq_nonneg d) (pow_nonneg (hp_pos.le.trans hp_le_qHi) 3)
            have h14 : p * d ^ 4 ≤ val qHi * val Dhi ^ 4 :=
              mul_le_mul hp_le_qHi hd4 (pow_nonneg hcond.hd0 4) (hp_pos.le.trans hp_le_qHi)
            linarith
          have h5_arg : ((val qHi + val Dhi) ^ 5 + (val qHi - val Dhi) ^ 5) / 32 ≤ val mPArg := by
            have heq : ((val qHi + val Dhi) ^ 5 + (val qHi - val Dhi) ^ 5) / 32 =
                val ((qHi + Dhi) ^ 5 + (qHi - Dhi) ^ 5) / ((32 * U ^ 4 : ℤ) : ℝ) := by
              unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
            exact heq.le.trans (le_val_ceilDiv _ (by have := u_pos_z; positivity))
          have h1 : m ≤ val mPArg ^ (1 / 5 : ℝ) := by
            have hp := Real.rpow_le_rpow (pow_nonneg hcond.hm0 5) (hP.trans (h5_mono.trans h5_arg)) (by norm_num : (0 : ℝ) ≤ 1 / 5)
            rw [← Real.rpow_natCast m 5, ← Real.rpow_mul hcond.hm0] at hp
            norm_num at hp; exact hp
          exact (h1.trans (by simpa using rpowHi_sound hmP_pos (by norm_num : (0 : ℤ) < 5) ha3)).trans
            (Fixed.val_le.mpr (le_max_right _ _))
      dsimp only [mZ]
      rcases le_total qHi (max mK mP) with h | h
      · rw [min_eq_left h]; exact hm_q
      · rw [min_eq_right h]; exact hm_max
    -- Bound M_r, B_r, f_r
    have hM_le : m ^ 2 / p ^ (4 / 5 : ℝ) ≤ val MZ := by
      have hpPow_le : val pPow ≤ p ^ (4 / 5 : ℝ) :=
        (show val pPow ≤ val pLo ^ (4 / 5 : ℝ) by simpa [pPow] using rpowLo_sound (num := 4) (by have := u_pos_z; omega : 0 < pLo) (by norm_num : (0 : ℤ) < 5)).trans
          (Real.rpow_le_rpow (Fixed.val_pos.mpr (by have := u_pos_z; omega)).le hpLo_le (by norm_num))
      have h1 : m ^ 2 / p ^ (4 / 5 : ℝ) ≤ val mZ ^ 2 / val pPow :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hcond.hm0 hm_le 2) (Fixed.val_pos.mpr hpPow_pos) hpPow_le
      have h2 : val mZ ^ 2 / val pPow = val (mZ * mZ) / (pPow : ℤ) := by
        unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (pPow : ℝ) ≠ 0 by exact_mod_cast hpPow_pos.ne')]
      exact h1.trans (h2.le.trans (le_val_ceilDiv (mZ * mZ) hpPow_pos))
    have hB_le : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) * p ^ (1 / 5 : ℝ) ≤ val BZ := by
      have hc33_ge : (33 / 32 : ℝ) ≤ val c33 := by
        have h := le_val_ceilDiv (33 * U) (by norm_num : (0 : ℤ) < 32)
        have heq : val (33 * U) / ((32 : ℤ) : ℝ) = 33 / 32 := by unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
        linarith
      have h1 : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) ≤ val (rpowHi c33 1 5) :=
        (Real.rpow_le_rpow (by norm_num) hc33_ge (by norm_num)).trans
          (by simpa using rpowHi_sound (by decide : 0 < c33) (by norm_num : (0 : ℤ) < 5) ha4)
      have h2 : (5 : ℝ) ^ (-37 / 125 : ℝ) ≤ val (rpowHi (5 * U) (-37) 125) := by
        have h5 : val (5 * U) = 5 := by rw [show val (5 * U) = 5 * val U by unfold val; push_cast; ring, val_U, mul_one]
        have h := rpowHi_sound (by have := u_pos_z; omega : 0 < 5 * U) (by norm_num : (0 : ℤ) < 125) ha5
        rw [h5] at h; simpa using h
      have hfac : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) ≤ val factor :=
        (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)).trans (le_val_up _ _)
      have hp5 : p ^ (1 / 5 : ℝ) ≤ val (rpowHi qHi 1 5) :=
        (Real.rpow_le_rpow hp_pos.le hp_le_qHi (by norm_num)).trans
          (by simpa using rpowHi_sound (by omega : 0 < qHi) (by norm_num : (0 : ℤ) < 5) ha2)
      exact (mul_le_mul hfac hp5 (by positivity) (le_trans (by positivity) hfac)).trans (le_val_up _ _)
    have hf_le : m / p ≤ val fZ := by
      have h1 : m / p ≤ 1 := (div_le_one hp_pos).mpr hcond.hmp
      have h2 : m / p ≤ val (ceilDiv (mZ * U) pLo) := by
        have ha : m / p ≤ val mZ / val pLo :=
          div_le_div₀ (Fixed.val_nonneg.mpr hm_nn) hm_le (Fixed.val_pos.mpr (by omega)) hpLo_le
        have hb : val mZ / val pLo = val (mZ * U) / (pLo : ℤ) := by
          unfold val; push_cast; field_simp [Fixed.unit_pos.ne', (show (pLo : ℝ) ≠ 0 by exact_mod_cast (show 0 < pLo by omega).ne')]
        exact ha.trans (hb.le.trans (le_val_ceilDiv (mZ * U) (by omega)))
      dsimp only [fZ]
      rcases le_total U (ceilDiv (mZ * U) pLo) with h | h
      · rw [min_eq_left h, val_U]; exact h1
      · rw [min_eq_right h]; exact h2
    -- Tail for x ≥ 40: M_r ≤ 576, B_r ≤ 2 (since (33/32)^(1/5)*5^(-37/125)*24^(1/5) < 1.2 < 2), e ≤ x, 576 + 2*x^2 ≤ 4*x^2!
    refine r11LeafCommon_sound hleaf (by positivity) (by positivity) (div_nonneg hcond.hm0 hp_pos.le) hcond.hb0
      hM_le hB_le hf_le hb_ge hM_nn hB_nn hf_nn hb_nn hx hbr ?_
    intro hx40
    have hM576 : m ^ 2 / p ^ (4 / 5 : ℝ) ≤ 576 := by
      have hp1 : (1 : ℝ) ≤ p ^ (4 / 5 : ℝ) := Real.one_le_rpow hcond.hp1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hcond.hm0, hcond.hmp, hcond.hp24]
    have hB2 : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) * p ^ (1 / 5 : ℝ) ≤ 2 := by
      have h5 : (5 : ℝ) ^ (-37 / 125 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have h33p : ((33 / 32 : ℝ) ^ (1 / 5 : ℝ) * p ^ (1 / 5 : ℝ)) ^ 5 ≤ 2 ^ 5 := by
        rw [mul_pow, ← Real.rpow_natCast _ 5, ← Real.rpow_natCast _ 5,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hp_pos.le]
        norm_num; linarith [hcond.hp24]
      have hle2 : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * p ^ (1 / 5 : ℝ) ≤ 2 :=
        le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num) h33p
      calc
        _ ≤ (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * 1 * p ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
        _ ≤ 2 := by simpa using hle2
    have hr_le_x : Balance.radius x ≤ x := by
      unfold Balance.radius; rw [div_le_iff₀ (by linarith)]; nlinarith
    have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
    have he2 : (Balance.radius x - b) ^ 2 ≤ x ^ 2 := by nlinarith [hcond.hb0]
    nlinarith

set_option maxHeartbeats 1800000 in
theorem checkRowTree4_sound {s0 s1 p0 p1 : ℤ} {t : RowTree}
    (ht : checkRowTree4 s0 s1 p0 p1 t = true)
    {s p d V m b x : ℝ} (hs0 : val s0 ≤ s) (hs1 : s ≤ val s1) (hp0 : val p0 ≤ p) (hp1 : p ≤ val p1)
    (hcond : QuarticDiagCond s p d V m b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R11QuarticGoal p m b x := by
  induction t generalizing s0 s1 p0 p1 with
  | splitS mid l r ihl ihr =>
    simp only [checkRowTree4, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases le_total s (val mid) with hle | hge
    · exact ihl ht.1.2 hs0 hle hp0 hp1
    · exact ihr ht.2 hge hs1 hp0 hp1
  | splitP mid l r ihl ihr =>
    simp only [checkRowTree4, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases le_total p (val mid) with hle | hge
    · exact ihl ht.1.2 hs0 hs1 hp0 hle
    · exact ihr ht.2 hs0 hs1 hge hp1
  | empty | easy | segs _ _ =>
    exact checkRowLeaf4_sound (by simpa only [checkRowTree4] using ht) hs0 hs1 hp0 hp1 hcond hx hbr

/-- Analytic origin bound for quartic `(r11)` on `0 ≤ s ≤ 1/256`. -/
theorem r11_quartic_origin {s p d V m b x : ℝ} (hs1 : s ≤ 1 / 256)
    (hcond : QuarticDiagCond s p d V m b) (hx : 0 ≤ x) (hbr : b ≤ Balance.radius x) :
    R11QuarticGoal p m b x := by
  refine ⟨0, le_rfl, ?_⟩
  simp only [zero_mul, neg_zero, exp_zero, mul_one, one_mul]
  have hs0 := hcond.hs0
  have hp_pos : 0 < p := by linarith [hcond.hp1]
  -- 1. t = (2s/3)^(3/2) ≤ 0.04 * s (since (2/3)^3 * (1/256) = 8/(27*256) < 0.00116 < 0.0016 = 0.04^2)
  set t := (2 * s / 3) ^ (3 / 2 : ℝ)
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_le : t ≤ 4 / 100 * s := by
    apply le_of_sq_le_sq _ (by linarith)
    dsimp only [t]; rw [rpow_three_halves_sq (by linarith)]
    have : s ^ 3 = s * s ^ 2 := by ring
    nlinarith [sq_nonneg s]
  have hp_lo : 1 + 95 / 100 * s ≤ p := by
    have : s ^ 2 / 4 ≤ s / 1024 := by nlinarith
    linarith [hcond.hp_lo3]
  have hp_hi : p ≤ 1 + 105 / 100 * s := by
    have : s ^ 2 / 4 ≤ s / 1024 := by nlinarith
    linarith [hcond.hp_hi, hcond.hV0]
  have hp_101 : p ≤ 101 / 100 := by linarith
  have hd_hi : d ≤ 1 - 95 / 100 * s := by
    have : s ^ 2 / 4 ≤ s / 1024 := by nlinarith
    linarith [hcond.hd_hi2]
  -- 2. Prove M = m^2 / p^(4/5) ≤ 1, i.e., m^5 ≤ p^2!
  have hm5_le_p2 : m ^ 5 ≤ p ^ 2 := by
    rcases hcond.hm_bound with hK | hP
    · -- Klein case: Mklein ≤ 1 + s^2/4, and (1 + s^2/4)^4 ≤ p!
      have hMk : min (min 4 (1 + s ^ 2 / 4)) (min (1 + s / 2) ((p + 1 + 4 * Real.sqrt p) / 6)) ≤ 1 + s ^ 2 / 4 :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hMk_nn : 0 ≤ min (min 4 (1 + s ^ 2 / 4)) (min (1 + s / 2) ((p + 1 + 4 * Real.sqrt p) / 6)) :=
        le_min (le_min (by norm_num) (by positivity)) (le_min (by linarith) (by positivity))
      have h4 : (1 + s ^ 2 / 4) ^ 4 ≤ p := by
        have hs2 : s ^ 2 ≤ s / 256 := by nlinarith
        have h1 : (1 + s ^ 2 / 4) ≤ 1 + s / 1024 := by linarith
        have h2 : (1 + s / 1024) ^ 4 ≤ 1 + 95 / 100 * s := by
          have : s ^ 2 ≤ s := by nlinarith
          have : s ^ 3 ≤ s := by nlinarith
          have : s ^ 4 ≤ s := by nlinarith
          nlinarith
        exact (pow_le_pow_left₀ (by positivity) h1 4).trans (h2.trans hp_lo)
      have hpow : _ ≤ (1 + s ^ 2 / 4) ^ 4 * p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMk_nn hMk 4) hp_pos.le
      nlinarith
    · -- The sum of the two fifth powers is increasing in the determinant.
      set D := 1 - 95 / 100 * s
      have hmono : (p + d) ^ 5 + (p - d) ^ 5 ≤ (p + D) ^ 5 + (p - D) ^ 5 := by
        have h2 := pow_le_pow_left₀ hcond.hd0 hd_hi 2
        have h4 := pow_le_pow_left₀ hcond.hd0 hd_hi 4
        linarith only [mul_le_mul_of_nonneg_left h2 (pow_nonneg hp_pos.le 3),
          mul_le_mul_of_nonneg_left h4 hp_pos.le]
      replace hP := hP.trans (div_le_div_of_nonneg_right hmono (by norm_num))
      have h1 : (p + D) / 2 ≤ 1 + 5 / 100 * s := by dsimp only [D]; linarith
      have h2 : (p - D) / 2 ≤ 105 / 100 * s := by dsimp only [D]; linarith
      have h1_nn : 0 ≤ (p + D) / 2 := by dsimp only [D]; linarith [hcond.hd0]
      have h2_nn : 0 ≤ (p - D) / 2 := by dsimp only [D]; linarith [hcond.hd_hi1]
      have hsum : ((p + D) ^ 5 + (p - D) ^ 5) / 32 = ((p + D) / 2) ^ 5 + ((p - D) / 2) ^ 5 := by ring
      rw [hsum] at hP
      have ha := pow_le_pow_left₀ h1_nn h1 5
      have hb := pow_le_pow_left₀ h2_nn h2 5
      have hpoly : (1 + 5 / 100 * s) ^ 5 + (105 / 100 * s) ^ 5 ≤ (1 + 95 / 100 * s) ^ 2 := by
        have hs2 : s ^ 2 ≤ s / 256 := by nlinarith
        have hs3 : s ^ 3 ≤ s / 256 := by nlinarith
        have hs4 : s ^ 4 ≤ s / 256 := by nlinarith
        have hs5 : s ^ 5 ≤ s / 256 := by nlinarith
        nlinarith
      have hp2 : (1 + 95 / 100 * s) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) hp_lo 2
      linarith
  have hM_le1 : m ^ 2 / p ^ (4 / 5 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hpow : (m ^ 2) ^ 5 ≤ (p ^ (4 / 5 : ℝ)) ^ 5 := by
      rw [← pow_mul, show 2 * 5 = 5 * 2 by rfl, pow_mul, ← Real.rpow_natCast (p ^ (4 / 5 : ℝ)) 5, ← Real.rpow_mul hp_pos.le]
      norm_num
      have := pow_le_pow_left₀ (pow_nonneg hcond.hm0 5) hm5_le_p2 2
      simpa [← pow_mul] using this
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
  -- 3. B ≤ (33/32)^(1/5) * 5^(-37/125) * (101/100)^(1/5) ≤ 82/100
  have hB_le : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) * p ^ (1 / 5 : ℝ) ≤ 82 / 100 := by
    have hle : _ ≤ (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) * (101 / 100 : ℝ) ^ (1 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp_pos.le hp_101 (by norm_num)) (by positivity)
    refine hle.trans ?_
    set c33 := ceilDiv (33 * U) 32
    have hc33_ge : (33 / 32 : ℝ) ≤ val c33 := by
      have h := le_val_ceilDiv (33 * U) (by norm_num : (0 : ℤ) < 32)
      have heq : val (33 * U) / ((32 : ℤ) : ℝ) = 33 / 32 := by unfold val; push_cast; field_simp [Fixed.unit_pos.ne']
      linarith
    have h1 : (33 / 32 : ℝ) ^ (1 / 5 : ℝ) ≤ val (rpowHi c33 1 5) :=
      (Real.rpow_le_rpow (by norm_num) hc33_ge (by norm_num)).trans
        (by simpa using rpowHi_sound (num := 1) (by decide : 0 < c33) (by norm_num : (0 : ℤ) < 5) (by decide +kernel))
    have h2 : (5 : ℝ) ^ (-37 / 125 : ℝ) ≤ val (rpowHi (5 * U) (-37) 125) := by
      have h5 : val (5 * U) = 5 := by rw [show val (5 * U) = 5 * val U by unfold val; push_cast; ring, val_U, mul_one]
      have h := rpowHi_sound (num := -37) (by have := u_pos_z; omega : 0 < 5 * U) (by norm_num : (0 : ℤ) < 125) (by decide +kernel)
      rw [h5] at h; simpa using h
    have h3 : (101 / 100 : ℝ) ^ (1 / 5 : ℝ) ≤ val (rpowHi (101 * U / 100) 1 5) := by
      have hc : val (101 * U / 100) = 101 / 100 := by unfold val; norm_num [U, Fixed.unit]
      have h := rpowHi_sound (num := 1) (by decide : 0 < 101 * U / 100) (by norm_num : (0 : ℤ) < 5) (by decide +kernel)
      rw [hc] at h; simpa using h
    have h4 : up (up (rpowHi c33 1 5) (rpowHi (5 * U) (-37) 125)) (rpowHi (101 * U / 100) 1 5) ≤ 82 * U / 100 := by
      decide +kernel
    have h5 : val (up (up (rpowHi c33 1 5) (rpowHi (5 * U) (-37) 125)) (rpowHi (101 * U / 100) 1 5)) ≤ 82 / 100 :=
      (Fixed.val_le.mpr h4).trans (by unfold val; norm_num [U, Fixed.unit])
    have h12 := (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)).trans (le_val_up _ _)
    exact ((mul_le_mul h12 h3 (by positivity) (le_trans (by positivity) h12)).trans (le_val_up _ _)).trans h5
  have hr_nn : 0 ≤ Balance.radius x := by unfold Balance.radius; positivity
  have he2 : (Balance.radius x - b) ^ 2 ≤ Balance.radius x ^ 2 := by nlinarith [hcond.hb0]
  have hrc := rcoerce hx
  nlinarith [show (0 : ℝ) ≤ (33 / 32 : ℝ) ^ (1 / 5 : ℝ) * (5 : ℝ) ^ (-37 / 125 : ℝ) * p ^ (1 / 5 : ℝ) by positivity]

end QuarticSoundness

end CosetCert
end Lieb
