module

public import LiebMasterReductionLean.ClockBoundary

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Clock
open Real Levels Fixed
theorem Entry.price {e : Entry} {i j : ℕ} {a x t : ℝ}
    (he : e.Covers (response i j a) 0 360) (hx : validShape x) (ht : 1 ≤ t) :
    val e.total.base + val e.total.slope*log t ≤ plan.J x i j (a*t) := by
  rw [expanded,Finset.range_eq_Ico]
  exact (e.total.base_le hx _).trans ((e.eval_total hx _).trans
    (add_le_add (he _ hx _ ht) le_rfl))

structure Stepper where
  stop : ℕ → ℕ
  sample : ℕ → ℤ

namespace Stepper

def Valid (s : Stepper) (g : ℕ → ℝ) (h : ℕ) :=
  ∀ l, l < h → l < s.stop l ∧
    ∀ n, l ≤ n → n < h → n < boundary l → n < s.stop l →
        0 ≤ g n ∧ val (s.sample l) ≤ g n

def go (s : Stepper) (h : ℕ) : ℕ → ℕ → Entry
  | 0,_ => .zero
  | fuel+1,l => if l < h then
      let u := min (min h (boundary l)) (s.stop l)
      (Entry.block l u (s.sample l)).add (s.go h fuel u)
    else .zero

def run (s : Stepper) (h : ℕ) := s.go h h 0

theorem covered {s : Stepper} {h : ℕ} {g : ℕ → ℝ}
    (hh : h ≤ 360) (hs : s.Valid g h) (fuel l : ℕ) (hl : l ≤ h) (hf : h ≤ l+fuel) :
    (s.go h fuel l).Covers g l h := by
  induction fuel generalizing l with
  | zero =>
    obtain rfl : l = h := by omega
    exact Entry.empty _ _
  | succ fuel ih =>
    rw [go]
    split
    next ht =>
      have ha := available l (ht.trans_le hh)
      obtain ⟨hb,hc⟩ := hs l ht
      refine Entry.joined (by omega) (by omega)
        (Entry.block_bound (by omega) (by omega) ?_) (ih _ (by omega) (by omega))
      intro n hn hu
      exact hc n hn (by omega) (by omega) (by omega)
    next ht =>
      obtain rfl : l = h := by omega
      exact Entry.empty _ _

theorem sound {s : Stepper} {h : ℕ} {g : ℕ → ℝ}
    (hh : h ≤ 360) (hs : s.Valid g h) : (s.run h).Covers g 0 h :=
  covered hh hs _ _ (Nat.zero_le _) (by omega)
end Stepper

end Clock
end Lieb
