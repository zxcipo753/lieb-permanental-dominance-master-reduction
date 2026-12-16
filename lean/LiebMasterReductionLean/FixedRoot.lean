module

public import LiebMasterReductionLean.FixedFraction

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open Resolvent WeakAxis

def length (x : ℤ) : ℕ := 5 + (11*x/unit).toNat
def rootCheck (g z m x : ℤ) : Bool :=
  let y := g-x
  decide (0 < x) && decide (0 < y) && decide (x*y ≤ z*unit) &&
    decide (m ≤ clo x (length x) + clo y (length y))

theorem prod_le {x y z : ℤ} (h : x*y ≤ z*unit) :
    val x*val y ≤ val z := by
  have hu := unit_pos
  unfold val
  field_simp
  rw [mul_comm z] at h
  exact_mod_cast h

theorem root_sound {g z m x : ℤ} (h : rootCheck g z m x = true) :
    Floor (val g) (val z) (val m) := by
  simp only [rootCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,hm⟩ := h
  have hp := val_pos.mpr hx
  have hq := val_pos.mpr hy
  have hw := prod_le hz
  have hsum : val g = val x + val (g-x) := by rw [val_sub]; ring
  have he := val_le.mpr hm
  rw [val_add] at he
  have ht := he.trans (add_le_add (clo_le hx _) (clo_le hy _))
  rw [← P_roots hp hq] at ht
  exact ⟨by linarith,(mul_pos hp hq).le.trans hw,ht.trans
    (P_mono (add_pos hp hq).le (mul_pos hp hq).le hsum.ge hw)⟩

def corner (a b : Bool) (x : Form) : ℤ :=
  x.c + (if a then x.s else -x.s) + (if b then x.d else -x.d)

def sign (a : Bool) : ℝ := if a then 1 else -1

theorem corner_eq (a b : Bool) (x : Form) : val (corner a b x) = x.lin (sign a) (sign b) := by
  cases a <;> cases b <;> simp [corner,Form.lin,sign]

def pairCheck (g z m n : Form) (a b : Bool) (x : ℤ) : Bool :=
  rootCheck (corner a b g-g.e) (corner a b z-z.e)
    (max (corner a b m+m.e) (corner a b n+n.e)) x

theorem pair_sound {g z m n : Form} {x : ℤ} {a b : Bool} (h : pairCheck g z m n a b x = true) :
    safe g z m (sign a) (sign b) ∧ safe g z n (sign a) (sign b) := by
  unfold pairCheck at h
  have ht := root_sound h
  rw [val_sub,val_sub,corner_eq,corner_eq] at ht
  constructor
  · have he := val_le.mpr (le_max_left (corner a b m+m.e) (corner a b n+n.e))
    rw [val_add,corner_eq] at he
    exact ht.weaken le_rfl le_rfl he
  · have he := val_le.mpr (le_max_right (corner a b m+m.e) (corner a b n+n.e))
    rw [val_add,corner_eq] at he
    exact ht.weaken le_rfl le_rfl he

structure Roots where
  ll : ℤ
  lh : ℤ
  hl : ℤ
  hh : ℤ

def rectCheck (g z m n : Form) (r : Roots) : Bool :=
  pairCheck g z m n false false r.ll && pairCheck g z m n false true r.lh &&
  pairCheck g z m n true false r.hl && pairCheck g z m n true true r.hh

theorem rect_sound {g z m n : Form} {p : Point} {r : Roots} {G Z M N : ℝ}
    (hg : g.encloses p G) (hz : z.encloses p Z) (hm : m.encloses p M) (hn : n.encloses p N)
    (h : rectCheck g z m n r = true) : Floor G Z M ∧ Floor G Z N := by
  simp only [rectCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  obtain ⟨l₁,u₁⟩ := pair_sound h₁
  obtain ⟨l₂,u₂⟩ := pair_sound h₂
  obtain ⟨l₃,u₃⟩ := pair_sound h₃
  obtain ⟨l₄,u₄⟩ := pair_sound h₄
  exact ⟨four_corners hg hz hm l₁ l₂ l₃ l₄,four_corners hg hz hn u₁ u₂ u₃ u₄⟩

end Fixed
end Lieb
