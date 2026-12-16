module

/- Adapted from fanchenyiye666/lieb-permanental-dominance-s5-lean4,
   commit 22fd8a53c7b4bbdba8d2d70c61dcb8450bbd405a. See LICENSE-FiveCase. -/
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section


open scoped BigOperators

namespace LiebSubgroup

/-! ### Fast Kernel-Verified Integer Polynomial Reflection (`Trie`)

A complete binary tree of fixed depth `d` storing `ℤ` coefficients at the `2^d` leaves.
- Updating a leaf (`addAt`) takes `O(d)` steps (`d = 7` for 66 monomials in `F20`,
  `d = 10` for 715 monomials in `A4`).
- Equality of two trees (`t1 = t2`) is verified by pure kernel `decide` / `rfl`
  (zero custom axioms!).
-/

inductive IntTrie : ℕ → Type
  | leaf (val : ℤ) : IntTrie 0
  | node {d : ℕ} (left right : IntTrie d) : IntTrie (d + 1)
  deriving DecidableEq

namespace IntTrie

def zero : ∀ d : ℕ, IntTrie d
  | 0 => leaf 0
  | d + 1 => node (zero d) (zero d)

def get : ∀ {d : ℕ}, IntTrie d → ℕ → ℤ
  | 0, leaf v, _ => v
  | _ + 1, node l r, k => if k % 2 = 0 then get l (k / 2) else get r (k / 2)

def addAt : ∀ {d : ℕ}, IntTrie d → ℕ → ℤ → IntTrie d
  | 0, leaf v, _, c => leaf (v + c)
  | _ + 1, node l r, k, c =>
      if k % 2 = 0 then node (addAt l (k / 2) c) r
      else node l (addAt r (k / 2) c)

/-- Evaluate an `IntTrie d` against a basis evaluation function `φ : ℕ → ℝ`,
summing over all `k < 2^d`. -/
def eval : ∀ {d : ℕ}, IntTrie d → (ℕ → ℝ) → ℝ
  | 0, leaf v, φ => (v : ℝ) * φ 0
  | _ + 1, node l r, φ => eval l (fun j => φ (2 * j)) + eval r (fun j => φ (2 * j + 1))

lemma eval_zero : ∀ (d : ℕ) (φ : ℕ → ℝ), eval (zero d) φ = 0
  | 0, _ => by simp [zero, eval]
  | d + 1, φ => by
      simp [zero, eval, eval_zero d]

lemma eval_addAt : ∀ {d : ℕ} (t : IntTrie d) (k : ℕ) (_hk : k < 2 ^ d) (c : ℤ) (φ : ℕ → ℝ),
    eval (addAt t k c) φ = eval t φ + (c : ℝ) * φ k
  | 0, leaf v, k, hk, c, φ => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [addAt, eval, Int.cast_add]
      ring
  | d + 1, node l r, k, hk, c, φ => by
      by_cases hmod : k % 2 = 0
      · have hk' : k / 2 < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hk2 : 2 * (k / 2) = k := by omega
        simp only [addAt, hmod, ↓reduceIte, eval]
        rw [eval_addAt l (k / 2) hk' c (fun j => φ (2 * j)), hk2]
        ring
      · have hk' : k / 2 < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hk2 : 2 * (k / 2) + 1 = k := by omega
        simp only [addAt, hmod, ↓reduceIte, eval]
        rw [eval_addAt r (k / 2) hk' c (fun j => φ (2 * j + 1)), hk2]
        ring

/-- Accumulate a list of `(monomial_index, integer_coeff)` pairs into an `IntTrie d`. -/
def ofList (d : ℕ) (terms : List (ℕ × ℤ)) : IntTrie d :=
  terms.foldl (fun acc p => addAt acc p.1 p.2) (zero d)

lemma eval_foldl_addAt {d : ℕ} (terms : List (ℕ × ℤ))
    (hbound : ∀ p ∈ terms, p.1 < 2 ^ d) (t : IntTrie d) (φ : ℕ → ℝ) :
    eval (terms.foldl (fun acc p => addAt acc p.1 p.2) t) φ =
      eval t φ + (terms.map (fun p => (p.2 : ℝ) * φ p.1)).sum := by
  induction terms generalizing t with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hhd : hd.1 < 2 ^ d := hbound hd (by simp)
      have htl : ∀ p ∈ tl, p.1 < 2 ^ d := fun p hp => hbound p (by simp [hp])
      rw [ih htl (addAt t hd.1 hd.2), eval_addAt t hd.1 hhd hd.2 φ]
      ring

lemma eval_ofList {d : ℕ} (terms : List (ℕ × ℤ))
    (hbound : ∀ p ∈ terms, p.1 < 2 ^ d) (φ : ℕ → ℝ) :
    eval (ofList d terms) φ = (terms.map (fun p => (p.2 : ℝ) * φ p.1)).sum := by
  rw [ofList, eval_foldl_addAt terms hbound (zero d) φ, eval_zero, zero_add]

/-- Soundness of polynomial identity checking via `IntTrie`:
if two term lists produce the exact same `IntTrie d`, then their real evaluations agree
for EVERY basis evaluation `φ : ℕ → ℝ`! -/
theorem eval_eq_of_ofList_eq {d : ℕ} (lhs rhs : List (ℕ × ℤ))
    (hbl : ∀ p ∈ lhs, p.1 < 2 ^ d)
    (hbr : ∀ p ∈ rhs, p.1 < 2 ^ d)
    (heq : ofList d lhs = ofList d rhs)
    (φ : ℕ → ℝ) :
    (lhs.map (fun p => (p.2 : ℝ) * φ p.1)).sum =
      (rhs.map (fun p => (p.2 : ℝ) * φ p.1)).sum := by
  rw [← eval_ofList lhs hbl φ, ← eval_ofList rhs hbr φ, heq]

/-- Adding two `IntTrie d` pointwise. -/
def add : ∀ {d : ℕ}, IntTrie d → IntTrie d → IntTrie d
  | 0, leaf u, leaf v => leaf (u + v)
  | _ + 1, node l1 r1, node l2 r2 => node (add l1 l2) (add r1 r2)

lemma eval_add : ∀ {d : ℕ} (t1 t2 : IntTrie d) (φ : ℕ → ℝ),
    eval (add t1 t2) φ = eval t1 φ + eval t2 φ
  | 0, leaf u, leaf v, φ => by simp only [add, eval, Int.cast_add]; ring
  | d + 1, node l1 r1, node l2 r2, φ => by
      simp only [add, eval, eval_add l1 l2, eval_add r1 r2]; ring

/-- Scaling an `IntTrie d` by an integer `c`. -/
def scale : ∀ {d : ℕ}, ℤ → IntTrie d → IntTrie d
  | 0, c, leaf v => leaf (c * v)
  | _ + 1, c, node l r => node (scale c l) (scale c r)

lemma eval_scale : ∀ {d : ℕ} (c : ℤ) (t : IntTrie d) (φ : ℕ → ℝ),
    eval (scale c t) φ = (c : ℝ) * eval t φ
  | 0, c, leaf v, φ => by simp only [scale, eval, Int.cast_mul]; ring
  | d + 1, c, node l r, φ => by
      simp only [scale, eval, eval_scale c l, eval_scale c r]; ring

end IntTrie

/-! ### Canonical Sparse Binary Trie + Packed-Exponent Multivariate Polynomial Reflection

Each variable `i : Fin m` occupies a `b`-bit slot (base `B = 2^b`, e.g., `b = 3, B = 8` for
degree ≤ 4 in 9 variables -> depth `27`, or `b = 2, B = 4` for degree ≤ 2 in 10 variables -> depth `20`).
Monomial multiplication is simply `ℕ` addition `k₁ + k₂` when no slot overflows!
-/

inductive SparseTrie : ℕ → Type
  | empty {d : ℕ} : SparseTrie d
  | leaf (val : ℤ) : SparseTrie 0
  | node {d : ℕ} (left right : SparseTrie d) : SparseTrie (d + 1)
  deriving DecidableEq

namespace SparseTrie

def mkLeaf (v : ℤ) : SparseTrie 0 :=
  if v = 0 then empty else leaf v

def mkNode {d : ℕ} (l r : SparseTrie d) : SparseTrie (d + 1) :=
  match l, r with
  | empty, empty => empty
  | _, _ => node l r

def addAt : ∀ {d : ℕ}, SparseTrie d → ℕ → ℤ → SparseTrie d
  | 0, empty, _, c => mkLeaf c
  | 0, leaf v, _, c => mkLeaf (v + c)
  | _ + 1, empty, k, c =>
      if k % 2 = 0 then mkNode (addAt empty (k / 2) c) empty
      else mkNode empty (addAt empty (k / 2) c)
  | _ + 1, node l r, k, c =>
      if k % 2 = 0 then mkNode (addAt l (k / 2) c) r
      else mkNode l (addAt r (k / 2) c)

def eval : ∀ {d : ℕ}, SparseTrie d → (ℕ → ℝ) → ℝ
  | _, empty, _ => 0
  | 0, leaf v, φ => (v : ℝ) * φ 0
  | _ + 1, node l r, φ => eval l (fun j => φ (2 * j)) + eval r (fun j => φ (2 * j + 1))

lemma eval_mkLeaf (v : ℤ) (φ : ℕ → ℝ) : eval (mkLeaf v) φ = (v : ℝ) * φ 0 := by
  unfold mkLeaf
  split_ifs with h
  · subst h; simp [eval]
  · rfl

lemma eval_mkNode {d : ℕ} (l r : SparseTrie d) (φ : ℕ → ℝ) :
    eval (mkNode l r) φ = eval l (fun j => φ (2 * j)) + eval r (fun j => φ (2 * j + 1)) := by
  cases l <;> cases r <;> simp [mkNode, eval]

lemma eval_addAt : ∀ {d : ℕ} (t : SparseTrie d) (k : ℕ) (_hk : k < 2 ^ d) (c : ℤ) (φ : ℕ → ℝ),
    eval (addAt t k c) φ = eval t φ + (c : ℝ) * φ k
  | 0, empty, k, hk, c, φ => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [addAt, eval, eval_mkLeaf, zero_add]
  | 0, leaf v, k, hk, c, φ => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [addAt, eval, eval_mkLeaf, Int.cast_add]; ring
  | d + 1, empty, k, hk, c, φ => by
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ'] at hk; omega
      by_cases hmod : k % 2 = 0
      · have hk2 : 2 * (k / 2) = k := by omega
        simp only [addAt, hmod, ↓reduceIte, eval_mkNode, eval, eval_addAt empty (k / 2) hk' c,
          hk2, zero_add, add_zero]
      · have hk2 : 2 * (k / 2) + 1 = k := by omega
        simp only [addAt, hmod, ↓reduceIte, eval_mkNode, eval, eval_addAt empty (k / 2) hk' c,
          hk2, zero_add]
  | d + 1, node l r, k, hk, c, φ => by
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ'] at hk; omega
      by_cases hmod : k % 2 = 0
      · have hk2 : 2 * (k / 2) = k := by omega
        simp only [addAt, hmod, ↓reduceIte, eval_mkNode, eval, eval_addAt l (k / 2) hk' c, hk2]; ring
      · have hk2 : 2 * (k / 2) + 1 = k := by omega
        simp only [addAt, hmod, ↓reduceIte, eval_mkNode, eval, eval_addAt r (k / 2) hk' c, hk2]; ring

/-- Evaluate a `b`-bit packed monomial `k` on variables `x : Fin m → ℝ`:
`packedMonEval b x k = ∏ i : Fin m, (x i) ^ ((k / (2^b)^i) % 2^b)`. -/
def packedMonEval (b : ℕ) {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∏ i : Fin m, (x i) ^ ((k / (2 ^ b) ^ i.val) % (2 ^ b))

/-- Exact non-carrying addition property for base-`B` packed exponents. -/
lemma base_digit_add (B : ℕ) (hB : 0 < B) :
    ∀ (m a c : ℕ),
      (∀ i < m, (a / B ^ i) % B + (c / B ^ i) % B < B) →
      ∀ i < m, ((a + c) / B ^ i) % B = (a / B ^ i) % B + (c / B ^ i) % B := by
  intro m
  induction m with
  | zero => intro _ _ _ i hi; omega
  | succ m ih =>
    intro a c hdig i hi
    cases i with
    | zero =>
      have h0 := hdig 0 (by omega)
      simp only [pow_zero, Nat.div_one] at h0 ⊢
      rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
    | succ j =>
      have h0 := hdig 0 (by omega)
      simp only [pow_zero, Nat.div_one] at h0
      have hdiv_add : (a + c) / B = a / B + c / B := by
        have ha : a = B * (a / B) + a % B := (Nat.div_add_mod a B).symm
        have hc : c = B * (c / B) + c % B := (Nat.div_add_mod c B).symm
        have hsum : a + c = (a % B + c % B) + B * (a / B + c / B) := by
          linarith [mul_add B (a / B) (c / B)]
        rw [hsum, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0, zero_add]
      have hpow : B ^ (j + 1) = B * B ^ j := by rw [pow_succ, mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        hdiv_add]
      refine ih (a / B) (c / B) (fun t ht => ?_) j (by omega)
      have hstep := hdig (t + 1) (by omega)
      have hpt : B ^ (t + 1) = B * B ^ t := by rw [pow_succ, mul_comm]
      rw [hpt, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hstep
      exact hstep

/-- Multiplicativity of `packedMonEval` under `ℕ` addition when no digit overflows. -/
lemma packedMonEval_add (b : ℕ) {m : ℕ} (x : Fin m → ℝ) (k₁ k₂ : ℕ)
    (hnc : ∀ i : Fin m, (k₁ / (2 ^ b) ^ i.val) % (2 ^ b) + (k₂ / (2 ^ b) ^ i.val) % (2 ^ b) < 2 ^ b) :
    packedMonEval b x (k₁ + k₂) = packedMonEval b x k₁ * packedMonEval b x k₂ := by
  unfold packedMonEval
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hdig := base_digit_add (2 ^ b) (by positivity) m k₁ k₂
    (fun t ht => hnc ⟨t, ht⟩) i.val i.isLt
  rw [hdig, pow_add]

/-- Add a scaled product of two sparse term-lists `p, q : List (ℕ × ℤ)` into a `SparseTrie d`. -/
def addScaledMul {d : ℕ} (c : ℤ) (p q : List (ℕ × ℤ)) (t : SparseTrie d) : SparseTrie d :=
  if c = 0 then t
  else p.foldl (fun acc1 u =>
    q.foldl (fun acc2 v => addAt acc2 (u.1 + v.1) (c * u.2 * v.2)) acc1) t

/-- Evaluate a sparse term list `p : List (ℕ × ℤ)` using `φ : ℕ → ℝ`. -/
def evalTerms (p : List (ℕ × ℤ)) (φ : ℕ → ℝ) : ℝ :=
  (p.map (fun u => (u.2 : ℝ) * φ u.1)).sum

lemma eval_addScaledMul {d b m : ℕ} (c : ℤ) (p q : List (ℕ × ℤ))
    (t : SparseTrie d) (x : Fin m → ℝ)
    (hbounds : ∀ u ∈ p, ∀ v ∈ q,
      u.1 + v.1 < 2 ^ d ∧
      ∀ i : Fin m, (u.1 / (2 ^ b) ^ i.val) % (2 ^ b) + (v.1 / (2 ^ b) ^ i.val) % (2 ^ b) < 2 ^ b) :
    eval (addScaledMul c p q t) (packedMonEval b x) =
      eval t (packedMonEval b x) + (c : ℝ) * evalTerms p (packedMonEval b x) * evalTerms q (packedMonEval b x) := by
  unfold addScaledMul
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [hc, ↓reduceIte]
    induction p generalizing t with
    | nil => simp [evalTerms]
    | cons u us ih =>
      simp only [List.foldl_cons, evalTerms, List.map_cons, List.sum_cons]
      have hinner : ∀ (t0 : SparseTrie d) (qs : List (ℕ × ℤ)),
          (∀ v ∈ qs, u.1 + v.1 < 2 ^ d ∧
            ∀ i : Fin m, (u.1 / (2 ^ b) ^ i.val) % (2 ^ b) + (v.1 / (2 ^ b) ^ i.val) % (2 ^ b) < 2 ^ b) →
          eval (qs.foldl (fun acc2 v => addAt acc2 (u.1 + v.1) (c * u.2 * v.2)) t0) (packedMonEval b x) =
            eval t0 (packedMonEval b x) +
              (c : ℝ) * ((u.2 : ℝ) * packedMonEval b x u.1) * evalTerms qs (packedMonEval b x) := by
        intro t0 qs hqs
        induction qs generalizing t0 with
        | nil => simp [evalTerms]
        | cons v vs ihq =>
          simp only [List.foldl_cons, evalTerms, List.map_cons, List.sum_cons]
          have hv := hqs v (by simp)
          rw [ihq (addAt t0 (u.1 + v.1) (c * u.2 * v.2)) (fun w hw => hqs w (by simp [hw])),
            eval_addAt t0 (u.1 + v.1) hv.1 (c * u.2 * v.2) (packedMonEval b x),
            packedMonEval_add b x u.1 v.1 hv.2]
          unfold evalTerms
          push_cast; ring
      rw [ih _ (fun u' hu' v hv => hbounds u' (by simp [hu']) v hv),
        hinner t q (fun v hv => hbounds u (by simp) v hv)]
      simp only [evalTerms]
      ring

end SparseTrie

end LiebSubgroup
