module

public import LiebMasterReductionLean.Linked

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

abbrev Joint (a b : ℕ) (J : Type) :=
  Matrix ((Fin b × Fin a) ⊕ J) ((Fin b × Fin a) ⊕ J) ℂ

variable {a b : ℕ} {J : Type}

def orbitGram (A : Joint a b J) : Pack a b := A.submatrix Sum.inl Sum.inl
def sideGram (A : Joint a b J) := A.submatrix Sum.inr Sum.inr
def reducedGram (A : Joint a b J) (f : Square a → ℂ) :=
  Direct (prices (orbitGram A) f) (sideGram A)

namespace Components
variable [NeZero a] {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

def weighted (w : Perm (Fin a) →* ℂ) (χ : G → ℂ) (g : c.liftGroup a) : ℂ :=
  χ (c.project a g) * wordCharacter w (c.packetAction a g)

def total (a : ℕ) [NeZero a] : c.liftGroup a →* ℤˣ :=
  (wordCharacter Perm.sign).comp (c.packetAction a)

def tieSign (a : ℕ) [NeZero a] (ε : G →* ℤˣ) : c.liftGroup a →* ℤˣ :=
  c.total a * ε.comp (c.project a)

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem term_coordinates (A : Joint a b J) (g : G) (τ : Word a b) :
    term A (c.coordinates a (g,τ)).val =
      (∏ i, term (block (orbitGram A) i (c.top g i)) (τ i)) * term (sideGram A) (c.side g) := by
  change term A (Equiv.sumCongr (Equiv.prodShear (c.top g) τ) (c.side g)) = _
  rw [term_sum]
  exact congrArg (· * term (sideGram A) (c.side g)) (Fintype.prod_prod_type _)

omit [DecidableEq J] [NeZero a] in
theorem term_reduced (A : Joint a b J) (g : G) (f : Square a → ℂ) :
    term (reducedGram A f) g.val =
      (∏ i, f (block (orbitGram A) i (c.top g i))) * term (sideGram A) (c.side g) := by
  rw [c.together g, term_sum]
  rfl

/-- A simultaneous action on packets and an invariant complement. Each
local scalar weight contributes once per source, before the top sum. -/
theorem weighted_identity (A : Joint a b J) (w : Perm (Fin a) →* ℂ) (χ : G → ℂ) :
    immanant (c.weighted w χ) A = immanant χ (reducedGram A (fourierEntry w)) := by
  have h1 : c.weighted w χ 1 = χ 1 := by simp [weighted]
  rw [immanant, immanant, h1, ← Equiv.sum_comp (c.coordinates a)
    (fun g => c.weighted w χ g * term A g.val), Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [c.term_reduced]
  simp only [fourierEntry, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [weighted, project_apply, packetAction_apply, term_coordinates, Finset.prod_mul_distrib]
  simp only [wordCharacter, MonoidHom.coe_mk, OneHom.coe_mk, localWord_apply]
  ring

theorem permanent_identity (A : Joint a b J) (χ : G → ℂ) :
    immanant (fun g : c.liftGroup a => χ (c.project a g)) A =
      immanant χ (reducedGram A permanent) := by
  have h := c.weighted_identity A 1 χ
  rw [entry_trivial] at h
  simpa [immanant, weighted, wordCharacter] using h

theorem determinant_identity (A : Joint a b J) (χ : G → ℂ) :
    immanant (fun g : c.liftGroup a => χ (c.project a g) * signCast (c.total a g)) A =
      immanant χ (reducedGram A det) := by
  have h := c.weighted_identity A (signCast.comp Perm.sign) χ
  rw [entry_sign] at h
  simpa [immanant, weighted, total, wordCharacter, map_prod] using h

/-- Both frequencies of the tied total-sign code, with the complementary
action retained. No choice of lifts enters the coefficient. -/
theorem tied_identity (A : Joint a b J) (χ : G → ℂ) (ε : G →* ℤˣ) :
    immanant (fun g : paritySubgroup (c.tieSign a ε) =>
      χ (c.project a (parityInclusion (c.tieSign a ε) g))) A =
      (immanant χ (reducedGram A permanent) +
        immanant (fun t : G => χ t * signCast (ε t)) (reducedGram A det)) / 2 := by
  rw [parity_immanant (c.tieSign a ε) (fun g => χ (c.project a g)),
    c.permanent_identity, ← c.determinant_identity]
  congr 3
  funext g
  simp only [tieSign, MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul]
  ring

end Components

theorem reduced_bound {a b : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {G : Subgroup (Perm (Fin b ⊕ J))} {A : Joint a b J} (hA : A.PosSemidef)
    (χ : G → ℂ) (ht : ∀ C : Matrix (Fin b ⊕ J) (Fin b ⊕ J) ℂ, C.PosSemidef →
      0 ≤ immanant χ C ∧ immanant χ C ≤ C.permanent) (f : Square a → ℂ)
    (hf : (prices (orbitGram A) f).PosSemidef)
    (hp : (prices (orbitGram A) f).permanent ≤ (orbitGram A).permanent) :
    0 ≤ immanant χ (reducedGram A f) ∧ immanant χ (reducedGram A f) ≤ A.permanent := by
  have hc : (sideGram A).PosSemidef := hA.submatrix _
  obtain ⟨hn,hu⟩ := ht _ (direct_psd hf hc)
  rw [direct_permanent hf hc] at hu
  exact ⟨hn, hu.trans ((mul_le_mul_of_nonneg_right hp (permanent_nonneg hc)).trans (cut_sum hA))⟩

end Lieb
