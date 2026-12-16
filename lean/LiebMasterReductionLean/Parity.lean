module

public import LiebMasterReductionLean.Lifts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (Perm I)}

def signCast : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)

def paritySubgroup (s : H →* ℤˣ) : Subgroup (Perm I) := s.ker.map H.subtype

def parityInclusion (s : H →* ℤˣ) : paritySubgroup s →* H :=
  Subgroup.inclusion (Subgroup.map_subtype_le _)

theorem parity_sum (s : H →* ℤˣ) (F : H → ℂ) :
    ∑ g : paritySubgroup s, F (parityInclusion s g) =
    ((∑ g : H, F g) + ∑ g : H, F g * signCast (s g)) / 2 := by
  let e : s.ker ≃ paritySubgroup s :=
    (s.ker.equivMapOfInjective H.subtype Subtype.val_injective).toEquiv
  rw [← Equiv.sum_comp e (fun g => F (parityInclusion s g))]
  change (∑ g : s.ker, F g.val) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ s.ker))
    (by intro g; simp : ∀ g, g ∈ Finset.univ.filter (· ∈ s.ker) ↔ g ∈ s.ker) F,
    Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rcases Int.units_eq_one_or (s g) with h|h
  · rw [ite_eq_left (MonoidHom.mem_ker.mpr h), h, map_one]
    ring
  · have hn : g ∉ s.ker := by rw [MonoidHom.mem_ker, h]; decide
    rw [ite_eq_right hn, h]
    simp [signCast]

/-- Projection onto a specified parity constraint, including a nonsplit tie. -/
theorem parity_immanant (s : H →* ℤˣ) (χ : H → ℂ) (A : Matrix I I ℂ) :
    immanant (fun g : paritySubgroup s => χ (parityInclusion s g)) A =
      (immanant χ A + immanant (fun g : H => χ g * signCast (s g)) A) / 2 := by
  have h := parity_sum s (fun g => χ g * term A g.val)
  unfold immanant
  simp only [map_one, mul_one]
  have hs : (∑ g : paritySubgroup s, χ (parityInclusion s g) * term A g.val) = _ := h
  rw [hs, ← mul_add, mul_div_assoc']
  congr 3
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

variable {a b : ℕ} [NeZero a] {G : Subgroup (Perm (Fin b))}

omit [NeZero a] in
theorem entry_trivial : fourierEntry (1 : Perm (Fin a) →* ℂ) = Matrix.permanent := by
  funext C
  simp only [fourierEntry, MonoidHom.one_apply, one_mul]
  exact (perm_rows C).symm

omit [NeZero a] in
theorem entry_sign : fourierEntry (signCast.comp (Perm.sign (α := Fin a))) = Matrix.det := by
  funext C
  rw [← det_transpose C, det_apply']
  rfl

def inflateTop (a : ℕ) [NeZero a] (χ : G → ℂ) (g : fullBase a G) :=
  χ (baseProjection a G g)

theorem scalar_permanent (A : Pack a b) (χ : G → ℂ) :
    immanant (inflateTop a χ) A = immanant χ (prices A permanent) := by
  have h : inflateTop a χ = liftWeight (1 : Perm (Fin a) →* ℂ) χ := by
    funext g
    simp [inflateTop, liftWeight, wordCharacter]
  rw [h, lift_identity, entry_trivial]

def totalSign (a : ℕ) [NeZero a] (G : Subgroup (Perm (Fin b))) : fullBase a G →* ℤˣ :=
  (wordCharacter Perm.sign).comp (baseInclusion G)

theorem scalar_determinant (A : Pack a b) (χ : G → ℂ) :
    immanant (fun g : fullBase a G => inflateTop a χ g * signCast (totalSign a G g)) A =
      immanant χ (prices A det) := by
  have h : (fun g : fullBase a G => inflateTop a χ g * signCast (totalSign a G g)) =
      liftWeight (signCast.comp Perm.sign) χ := by
    funext g
    simp [inflateTop, liftWeight, totalSign, wordCharacter, map_prod]
  rw [h, lift_identity, entry_sign]

/-- The product of local signs is required to equal ε of the top
permutation. The trivial ε enforces even total parity. -/
def tie (a : ℕ) [NeZero a] (ε : G →* ℤˣ) : fullBase a G →* ℤˣ :=
  totalSign a G * ε.comp (baseProjection a G)

theorem tie_criterion (ε : G →* ℤˣ) (g : fullBase a G) :
    g ∈ (tie a ε).ker ↔ totalSign a G g = ε (baseProjection a G g) := by
  rw [MonoidHom.mem_ker, tie, MonoidHom.mul_apply, MonoidHom.comp_apply, mul_eq_one_iff_eq_inv,
    Int.units_inv_eq_self]

/-- The two supported scalar frequencies with equal weight. -/
theorem tied_identity (A : Pack a b) (χ : G → ℂ) (ε : G →* ℤˣ) :
    immanant (fun g : paritySubgroup (tie a ε) =>
      inflateTop a χ (parityInclusion (tie a ε) g)) A =
    (immanant χ (prices A permanent) +
      immanant (fun t : G => χ t * signCast (ε t)) (prices A det)) / 2 := by
  rw [parity_immanant, scalar_permanent, ← scalar_determinant]
  congr 3
  funext g
  simp only [inflateTop, tie, MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul]
  ring

end Lieb
