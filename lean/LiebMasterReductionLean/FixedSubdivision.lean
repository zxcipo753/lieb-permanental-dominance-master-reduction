module

public import LiebMasterReductionLean.FixedPanel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
inductive Dim where
  | s | d | r

namespace Box

def left (b : Box) (i : Dim) (m : ℤ) : Box :=
  match i with
  | .s => {b with sh:=m}
  | .d => {b with dh:=m}
  | .r => {b with rh:=m}

def right (b : Box) (i : Dim) (m : ℤ) : Box :=
  match i with
  | .s => {b with sl:=m}
  | .d => {b with dl:=m}
  | .r => {b with rl:=m}

theorem divide {b : Box} (i : Dim) (m : ℤ)
    (hl : (b.left i m).covered) (hr : (b.right i m).covered) : b.covered := by
  intro s L c d r u v hb h
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ := hb
  cases i with
  | s =>
    rcases le_total s (val m) with hx|hx
    · exact hl ⟨a₁,hx,b₁,b₂,c₁,c₂⟩ h
    · exact hr ⟨hx,a₂,b₁,b₂,c₁,c₂⟩ h
  | d =>
    rcases le_total d (val m) with hx|hx
    · exact hl ⟨a₁,a₂,b₁,hx,c₁,c₂⟩ h
    · exact hr ⟨a₁,a₂,hx,b₂,c₁,c₂⟩ h
  | r =>
    rcases le_total r (val m) with hx|hx
    · exact hl ⟨a₁,a₂,b₁,b₂,c₁,hx⟩ h
    · exact hr ⟨a₁,a₂,b₁,b₂,hx,c₂⟩ h
end Box

/-- A subdivision may also carry certificates for a separate lower
bound. Each leaf is checked on the box passed down from the root. -/
inductive Tree (α : Type) where
  | cut (i : Dim) (m : ℤ) (l r : Tree α)
  | trial (w : Panel)
  | skip
  | alt (w : α)

namespace Tree
variable {α : Type}

def check (verify : α → Box → Bool) (b : Box) : Tree α → Bool
  | .cut i m l r => l.check verify (b.left i m) && r.check verify (b.right i m)
  | .trial w => w.check b
  | .skip => b.scaleCheck && b.excludes
  | .alt w => verify w b

theorem sound {verify : α → Box → Bool} (valid : ∀ {w b}, verify w b = true → b.covered)
    {b : Box} {t : Tree α} (h : t.check verify b = true) : b.covered := by
  induction t generalizing b with
  | cut i m l r ih jh =>
    simp only [check,Bool.and_eq_true] at h
    exact b.divide i m (ih h.1) (jh h.2)
  | trial w => exact Panel.sound (w:=w) h
  | skip => exact empty h
  | alt w => exact valid h

def test (b : Box) (t : Tree Empty) := t.check (fun x => nomatch x) b

theorem covered (b : Box) (t : Tree Empty) (h : test b t = true) : b.covered :=
  sound (verify:=fun x : Empty => nomatch x) (t:=t) (fun {w _} => nomatch w) h
end Tree

end Fixed
end Lieb
