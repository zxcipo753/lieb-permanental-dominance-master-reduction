module

public import LiebMasterReductionLean.AbelianOrbit
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Transfer by averaging conjugates of the permutation terms
-/

@[expose] public section
noncomputable section
open Equiv Matrix Module
open scoped ComplexOrder Classical
namespace Lieb.Reduction

variable {G : Type} [Group G] [Fintype G]

private def shifts (G : Type) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := fun v i => v (i*g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext v i; exact congrArg v (mul_one i)
  map_mul' g h := by ext v i; exact congrArg v (mul_assoc i g h).symm

theorem positive_of_traces (f : G → ℂ) (hc : ∀ x y, f (x*y) = f (y*x))
    (hh : (Matrix.of fun g h : G => f (h*g⁻¹)).IsHermitian)
    (ht : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), 0 ≤ ∑ g, f g * ρ.character g) :
    Positive f := by
  let M := Matrix.of fun g h : G => f (h*g⁻¹)
  apply hh.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let c : ℂ := hh.eigenvalues i
  let D := ∑ g, f g • shifts G g
  have hd (v : G → ℂ) : D v = M *ᵥ v := by
    funext x
    simp only [D,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,
      smul_eq_mul,mulVec,dotProduct,M,of_apply]
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro g
    change f g * v (x*g) = f (x*g*x⁻¹) * v (x*g)
    rw [hc (x*g),inv_mul_cancel_left]
  have hcomm (g : G) : D * shifts G g = shifts G g * D := by
    unfold D
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv
    intro k
    change _ = shifts G g * (f (g⁻¹*k*(g⁻¹)⁻¹) • shifts G (g⁻¹*k*(g⁻¹)⁻¹))
    rw [inv_inv,hc (g⁻¹*k),mul_inv_cancel_left,mul_smul_comm,smul_mul_assoc,
      ← map_mul,← map_mul,← mul_assoc g,mul_inv_cancel_left]
  let W := LinearMap.ker (D - c • (1 : End ℂ (G → ℂ)))
  have hw (v : G → ℂ) : v ∈ W ↔ D v = c • v := by
    simp [W,LinearMap.mem_ker,sub_eq_zero]
  let U : Subrepresentation (shifts G) :=
    { toSubmodule := W
      apply_mem_toSubmodule := by
        intro g v hv
        rw [hw,← mul_apply_eq_comp,hcomm,mul_apply_eq_comp,(hw v).mp hv,map_smul] }
  have hv : ⇑(hh.eigenvectorBasis i) ∈ W := by
    rw [hw,hd,hh.mulVec_eigenvectorBasis]
    simp [c,Complex.coe_smul]
  have : Nontrivial U.toSubmodule :=
    ⟨⟨⟨_,hv⟩,0,fun h => (WithLp.ofLp_eq_zero 2).ne.mpr
      (hh.eigenvectorBasis.orthonormal.ne_zero i) (congrArg Subtype.val h)⟩⟩
  have he : ∑ g, f g • U.toRepresentation g = c • (1 : End ℂ U.toSubmodule) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have h := (hw _).mp v.property
    simp only [D,LinearMap.sum_apply,LinearMap.smul_apply] at h
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,one_apply_eq_self,
      Submodule.coe_sum,Submodule.coe_smul_of_tower] using! h
  have h := ht _ U.toRepresentation
  have he' := congrArg (LinearMap.trace ℂ U.toSubmodule) he
  simp only [map_sum,map_smul,LinearMap.trace_one,smul_eq_mul] at he'
  have hh' : (0:ℂ) < finrank ℂ U.toSubmodule := Nat.cast_pos.mpr finrank_pos
  have hz : 0 ≤ c * (finrank ℂ U.toSubmodule : ℂ) := h.trans_eq he'
  have hz' := (mul_le_mul_iff_left₀ hh').mp ((zero_mul _).le.trans hz)
  exact Complex.re_le_re hz'

variable {I : Type} [Fintype I] [DecidableEq I] {L : Subgroup (Perm I)}

def classTerm (A : Matrix I I ℂ) (g : L) : ℂ :=
  ∑ u : L, term A (u*g*u⁻¹).val

theorem class_positive (hl : Upper L) {A : Matrix I I ℂ} (hp : A.PosSemidef) :
    Positive (fun g : L => (if g = 1 then (Fintype.card L : ℂ) * A.permanent else 0)
      - classTerm A g) := by
  apply positive_of_traces
  · intro x y
    simp only [mul_eq_one_comm (a := x)]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight x)
    intro u
    change term A (u*(x*y)*u⁻¹).val = term A (u*x*(y*x)*(u*x)⁻¹).val
    rw [_root_.mul_inv_rev]
    simp [mul_assoc]
  · have ht : Positive (fun g : L => term A g.val) := positive_term hp L.subtype
    have hs := posSemidef_sum Finset.univ (fun (u : L) _ => ht.submatrix (MulAut.conj u))
    have hd := (PosSemidef.one : (1 : Matrix L L ℂ).PosSemidef).smul
      (mul_nonneg (Nat.cast_nonneg (α := ℂ) (Fintype.card L)) (permanent_nonneg hp))
    convert hd.isHermitian.sub hs.isHermitian using 1
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.sum_apply,
      of_apply,submatrix_apply,smul_eq_mul,mul_inv_eq_one,eq_comm (a:=j) (b:=i),
      mul_ite,mul_one,mul_zero,classTerm,← map_inv,← map_mul]
    rfl
  · intro V _ _ _ ρ
    have ht (u : L) : ∑ g : L, term A (u*g*u⁻¹).val * ρ.character g =
        ∑ g : L, ρ.character g * term A g.val := by
      apply Fintype.sum_equiv (MulAut.conj u).toEquiv
      intro g
      change _ = ρ.character (u*g*u⁻¹) * _
      rw [Representation.char_conj,mul_comm]
      rfl
    simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,Representation.char_one,classTerm,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_nonneg]
    rw [mul_assoc,mul_comm A.permanent]
    exact mul_le_mul_of_nonneg_left (upper_weighted hl hp ρ) (Nat.cast_nonneg _)

theorem class_transfer {A : Matrix I I ℂ} (p : G →* Perm I) (hl : Upper p.range)
    (hp : A.PosSemidef) {f : G → ℂ} (hf : Positive f)
    (he : ∀ u : G, ∑ g, f g * term A (p (u*g*u⁻¹)) = ∑ g, f g * term A (p g)) :
    ∑ g, f g * term A (p g) ≤ (∑ g, if p g = 1 then f g else 0) * A.permanent := by
  have hx (g : G) : p.rangeRestrict g = 1 ↔ p g = 1 := Subtype.ext_iff
  have hb := (hf.product (Positive.pull (class_positive hl hp) p.rangeRestrict)).total
  have ht (u : p.range) :
      ∑ g : G, f g * term A (u*p.rangeRestrict g*u⁻¹).val = ∑ g, f g * term A (p g) := by
    obtain ⟨v,rfl⟩ := p.rangeRestrict_surjective u
    simpa only [map_mul,map_inv] using! he v
  simp only [hx,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,sub_nonneg,
    classTerm,Finset.mul_sum] at hb
  rw [Finset.sum_comm] at hb
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  have hpos (L : Subgroup (Perm I)) : (0:ℂ) < Fintype.card L :=
    Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ (hpos p.range)).mp
  refine hb.trans_eq ?_
  simp only [Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,mul_zero,zero_mul,mul_left_comm]

end Lieb.Reduction
