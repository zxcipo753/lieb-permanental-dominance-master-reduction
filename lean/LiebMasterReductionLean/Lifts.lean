module

public import LiebMasterReductionLean.BlockCut

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb

variable {a b : ℕ} [NeZero a]

abbrev Word (a b : ℕ) := Fin b → Perm (Fin a)

def topAction : wreath a b →* Perm (Fin b) where
  toFun g := (wreathEquiv.symm g).1
  map_one' := by
    have h : (1 : wreath a b) = wreathEquiv (1,fun _ => 1) := rfl
    rw [h, Equiv.symm_apply_apply]
  map_mul' := by
    intro g h
    obtain ⟨⟨σ,τ⟩,rfl⟩ := wreathEquiv.surjective g
    obtain ⟨⟨π,υ⟩,rfl⟩ := wreathEquiv.surjective h
    have he : wreathEquiv (a:=a) (b:=b) (σ,τ) * wreathEquiv (π,υ) =
        wreathEquiv (σ * π,fun i => τ (π i) * υ i) := Subtype.ext (Perm.ext fun _ => rfl)
    rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def localWord (g : wreath a b) : Word a b := (wreathEquiv.symm g).2

@[simp] theorem topAction_apply (σ : Perm (Fin b)) (τ : Word a b) :
    topAction (wreathEquiv (σ,τ)) = σ :=
  congrArg Prod.fst (Equiv.symm_apply_apply wreathEquiv (σ,τ))

@[simp] theorem localWord_apply (σ : Perm (Fin b)) (τ : Word a b) :
    localWord (wreathEquiv (σ,τ)) = τ :=
  congrArg Prod.snd (Equiv.symm_apply_apply wreathEquiv (σ,τ))

theorem localWord_mul (g h : wreath a b) (i : Fin b) :
    localWord (g*h) i = localWord g (topAction h i) * localWord h i := by
  obtain ⟨⟨σ,τ⟩,rfl⟩ := wreathEquiv.surjective g
  obtain ⟨⟨π,υ⟩,rfl⟩ := wreathEquiv.surjective h
  have he : wreathEquiv (a:=a) (b:=b) (σ,τ) * wreathEquiv (π,υ) =
      wreathEquiv (σ * π,fun i => τ (π i) * υ i) := Subtype.ext (Perm.ext fun _ => rfl)
  simp only [he, localWord_apply, topAction_apply]

/-- The product of the local weights extends to a character on the full
wreath group. Multiplication reindexes the first word by the second top. -/
def wordCharacter {R : Type} [CommMonoid R] (w : Perm (Fin a) →* R) :
    wreath a b →* R where
  toFun g := ∏ i, w (localWord g i)
  map_one' := by
    rw [show (1 : wreath a b) = wreathEquiv (1,fun _ => 1) from rfl]
    simp
  map_mul' g h := by
    simp only [localWord_mul, map_mul, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp (topAction h) (fun i => w (localWord g i))]

def fullBase (a : ℕ) [NeZero a] (G : Subgroup (Perm (Fin b))) :
    Subgroup (Perm (Fin b × Fin a)) :=
  (G.comap (topAction (a:=a))).map (wreath a b).subtype

def baseInclusion (G : Subgroup (Perm (Fin b))) : fullBase a G →* wreath a b :=
  Subgroup.inclusion (Subgroup.map_subtype_le _)

def baseProjection (a : ℕ) [NeZero a] (G : Subgroup (Perm (Fin b))) : fullBase a G →* G :=
  (topAction.comp (baseInclusion G)).codRestrict G (by
    rintro ⟨g, h, hh, rfl⟩
    exact hh)

def baseEquiv (a : ℕ) [NeZero a] (G : Subgroup (Perm (Fin b))) :
    G × Word a b ≃ fullBase a G :=
  let f : G × Word a b ≃ {p : Perm (Fin b) × Word a b // p.1 ∈ G} :=
    { toFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
      invFun := fun p => (⟨p.val.1,p.property⟩,p.val.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : {p : Perm (Fin b) × Word a b // p.1 ∈ G} ≃ G.comap (topAction (a:=a)) :=
    Equiv.subtypeEquiv wreathEquiv (by rintro ⟨σ,τ⟩; rw [Subgroup.mem_comap, topAction_apply])
  (f.trans e).trans ((G.comap (topAction (a:=a))).equivMapOfInjective (wreath a b).subtype
    Subtype.val_injective).toEquiv

variable {G : Subgroup (Perm (Fin b))}

theorem project_word (σ : G) (τ : Word a b) :
    baseProjection a G (baseEquiv a G (σ,τ)) = σ :=
  Subtype.ext (topAction_apply σ.val τ)

theorem include_word (σ : G) (τ : Word a b) :
    baseInclusion G (baseEquiv a G (σ,τ)) = wreathEquiv (σ.val,τ) := rfl

theorem term_word (A : Pack a b) (σ : G) (τ : Word a b) :
    term A (baseEquiv a G (σ,τ)).val = ∏ i, term (block A i (σ.val i)) (τ i) :=
  Fintype.prod_prod_type _

/-- Matrix coefficient of a local scalar type before the top sum. -/
def fourierEntry (w : Perm (Fin a) → ℂ) (C : Square a) :=
  ∑ g : Perm (Fin a), w g * term C g

def liftWeight (w : Perm (Fin a) →* ℂ) (χ : G → ℂ) (g : fullBase a G) : ℂ :=
  χ (baseProjection a G g) * wordCharacter w (baseInclusion G g)

/-- The scalar step of Section 6 for a full supported base and arbitrary
top group. This is an identity of complex immanants, including all phases. -/
theorem lift_identity (A : Pack a b) (w : Perm (Fin a) →* ℂ) (χ : G → ℂ) :
    immanant (liftWeight w χ) A = immanant χ (prices A (fourierEntry w)) := by
  have h1 : liftWeight w χ 1 = χ 1 := by simp [liftWeight]
  rw [immanant, immanant, h1, ← Equiv.sum_comp (baseEquiv a G)
    (fun g => liftWeight w χ g * term A g.val), Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  change _ = χ σ * ∏ i, ∑ g : Perm (Fin a), w g * term (block A i (σ.val i)) g
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [liftWeight, project_word, include_word, term_word, Finset.prod_mul_distrib, ← mul_assoc]
  change χ σ * (∏ i, w (localWord (wreathEquiv (σ.val,τ)) i)) * _ = _
  rw [localWord_apply]

end Lieb
