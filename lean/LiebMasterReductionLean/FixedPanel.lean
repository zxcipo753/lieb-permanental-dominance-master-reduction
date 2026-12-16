module

public import LiebMasterReductionLean.FixedLoad

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

namespace Fixed
open Real
open PairScale WeakAxis
/-- A box of scalar data is covered if the original disjunction holds
at every admissible tuple in the box. -/
def Box.covered (b : Box) : Prop :=
  ∀ ⦃s L c d r u v : ℝ⦄, b.inside s d r → Data s L c d r u v → Success s L c d r u v

structure Panel where
  e : Envelope
  more : Bool
  left : Roots
  right : Roots

def Panel.check (w : Panel) (b : Box) :=
  b.scaleCheck && w.e.check b && w.e.endCheck b w.more b.rl w.left &&
    w.e.endCheck b w.more b.rh w.right

theorem Panel.sound {b : Box} {w : Panel} (h : w.check b = true) : b.covered := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs,he⟩,hl⟩,hh⟩ := h
  intro s L c d r u v hb hd
  obtain ⟨p,hp⟩ := Located.exists_point hb hd hs
  have hg := Envelope.checked he
  have h₁ := Envelope.end_ok hp hg hl
  have h₂ := Envelope.end_ok hp hg hh
  exact (h₁.range h₂ hb.2.2.2.2.1 hb.2.2.2.2.2).success hp hg

theorem empty {b : Box} (h : (b.scaleCheck && b.excludes) = true) : b.covered := by
  intro s L c d r u v hb hd
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs,he⟩ := h
  obtain ⟨p,hp⟩ := Located.exists_point hb hd hs
  exact (Box.exclude_sound hp he).elim

end Fixed
end Lieb
