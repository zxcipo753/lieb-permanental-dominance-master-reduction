module

public import LiebMasterReductionLean.Reveal

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Reveal

variable {b : ℕ} {V : Matrix (Fin b) (Fin b) ℝ} {p : Perm (Fin b) → ℝ}

structure Law (p : Perm (Fin b) → ℝ) (V : Matrix (Fin b) (Fin b) ℝ) : Prop where
  entries : ∀ i j, 0 ≤ V i j
  nonneg : ∀ g, 0 ≤ p g
  total : ∑ g, p g = 1
  supported : ∀ g, 0 < p g → ∀ i, 0 < V i (g i)

def home (p : Perm (Fin b) → ℝ) (i : Fin b) := ∑ g with g i = i, p g

def bernoulli (h : ℝ) := -(h * Real.log h + (1-h) * Real.log (1-h))

def cost (d z h : ℝ) := h * Real.log d + (1-h) * Real.log z + bernoulli h / 2

def entropy (p : Perm (Fin b) → ℝ) := -(∑ g, p g * Real.log (p g))

def objective (p : Perm (Fin b) → ℝ) (V : Matrix (Fin b) (Fin b) ℝ) :=
  entropy p + ∑ g, p g * ∑ i, Real.log (V i (g i))

theorem home_nonneg (h : Law p V) (i : Fin b) : 0 ≤ home p i :=
  Finset.sum_nonneg fun g _ => h.nonneg g

theorem home_le_one (h : Law p V) (i : Fin b) : home p i ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg h.nonneg).trans_eq h.total

theorem away_sum (h : Law p V) (i : Fin b) :
    ∑ g with g i ≠ i, p g = 1 - home p i := by
  apply eq_sub_of_add_eq
  rw [add_comm, home, Finset.sum_filter_add_sum_filter_not, h.total]

theorem some_positive {T : Type} {s : Finset T} {f : T → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! he
  exact h.not_ge (Finset.sum_nonpos he)

theorem home_dichotomy (h : Law p V) (i : Fin b) :
    (0 < home p i → 0 < V i i) ∧ (0 < 1 - home p i → 0 < moving V i) := by
  constructor
  · intro hh
    obtain ⟨g,hg,hpos⟩ := some_positive hh
    have he := h.supported g hpos i
    rwa [(Finset.mem_filter.mp hg).2] at he
  · intro hh
    rw [← away_sum h i] at hh
    obtain ⟨g,hg,hpos⟩ := some_positive hh
    exact (h.supported g hpos i).trans_le (Finset.single_le_sum (f := V i)
      (fun j _ => h.entries i j) (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hg).2,
        Finset.mem_univ _⟩))

theorem home_pos (h : Law p V) {g : Perm (Fin b)} (hg : 0 < p g)
    {i : Fin b} (he : g i = i) : 0 < home p i :=
  hg.trans_le (Finset.single_le_sum (fun k _ => h.nonneg k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

theorem away_pos (h : Law p V) {g : Perm (Fin b)} (hg : 0 < p g)
    {i : Fin b} (he : g i ≠ i) : 0 < 1 - home p i := by
  rw [← away_sum h i]
  exact hg.trans_le (Finset.single_le_sum (fun k _ => h.nonneg k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

theorem relative_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x → 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  rcases hx.eq_or_lt with rfl|he
  · simpa using hy
  rw [← Real.log_div (hp he).ne' he.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp he) he)) he.le).trans ?_
  rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one]

theorem objective_nonpos (h : Law p V) (hv : V.permanent ≤ 1) : objective p V ≤ 0 := by
  have he (g : Perm (Fin b)) :
      p g * (∑ i, Real.log (V i (g i))) - p g * Real.log (p g) ≤
        (∏ i, V i (g i)) - p g := by
    have hn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => h.entries i (g i))
    rcases (h.nonneg g).eq_or_lt with h0|hg
    · simpa [← h0] using hn
    rw [← mul_sub, ← Real.log_prod (fun i _ => (h.supported g hg i).ne')]
    exact relative_term hg.le hn (fun _ => Finset.prod_pos fun i _ => h.supported g hg i)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun g _ => he g
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← perm_rows, h.total] at ht
  rw [objective, entropy, neg_add_eq_sub]
  exact ht.trans (sub_nonpos.mpr hv)

def calibrated (p : Perm (Fin b) → ℝ) (V : Matrix (Fin b) (Fin b) ℝ) :=
  Matrix.of fun i j => if j = i then Real.sqrt (home p i)
    else V i j / moving V i * Real.sqrt (1 - home p i)

theorem calibrated_law (h : Law p V) : Law p (calibrated p V) := by
  refine ⟨?_,h.nonneg,h.total,?_⟩
  · intro i j
    rw [calibrated, of_apply]
    split
    · exact Real.sqrt_nonneg _
    exact mul_nonneg (div_nonneg (h.entries _ _) (moving_nonneg h.entries _)) (Real.sqrt_nonneg _)
  · intro g hg i
    rw [calibrated, of_apply]
    split
    next he => exact Real.sqrt_pos.mpr (home_pos h hg he)
    next he =>
      have hu := away_pos h hg he
      exact mul_pos (div_pos (h.supported g hg i) ((home_dichotomy h i).2 hu)) (Real.sqrt_pos.mpr hu)

theorem calibrated_mass (h : Law p V) : (calibrated p V).permanent ≤ 1 := by
  refine (product_bound (calibrated_law h).entries).trans ?_
  have he (i : Fin b) : moving (calibrated p V) i ≤ Real.sqrt (1 - home p i) := by
    unfold moving
    rw [Finset.sum_congr rfl (g := fun j => V i j / moving V i * Real.sqrt (1-home p i))
      (fun j hj => by rw [calibrated, of_apply, ite_eq_right (Finset.mem_erase.mp hj).1]),
      ← Finset.sum_mul, ← Finset.sum_div]
    change moving V i / moving V i * _ ≤ _
    by_cases hz : moving V i = 0
    · rw [hz, zero_div,zero_mul]
      exact Real.sqrt_nonneg _
    rw [div_self hz, one_mul]
  refine Finset.prod_le_one₀ (fun i _ => Real.sqrt_nonneg _) fun i _ => Real.sqrt_le_one.mpr ?_
  have hi := pow_le_pow_left₀ (moving_nonneg (calibrated_law h).entries i) (he i) 2
  rw [Real.sq_sqrt (sub_nonneg.mpr (home_le_one h i))] at hi
  rw [show calibrated p V i i = Real.sqrt (home p i) from ite_eq_left rfl,
    Real.sq_sqrt (home_nonneg h i)]
  linarith only [hi]

end Reveal
end Lieb
