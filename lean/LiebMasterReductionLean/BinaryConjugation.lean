module

public import LiebMasterReductionLean.BinaryTransfer

/-!
# Independent conjugation on two cosets
-/

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Binary
open Inertia

variable {G I J : Type} [Group G] {p : G →* Perm I} {q : G →* Perm J}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {χ : G → ℂ}

theorem Independent.symm (h : Independent p q χ)
    (hc : ∀ x y, χ (x*y*x⁻¹) = χ y) : Independent q p χ := by
  intro u g
  obtain ⟨v,hv,hp,hq⟩ := h u⁻¹ g
  exact ⟨u*v*u⁻¹,(hc u v).trans hv,by simp only [map_mul,hq],
    by rw [map_mul,map_mul,hp,← map_mul,← map_mul]; group⟩

def Separated (p : G →* Perm I) (q : G →* Perm J) (χ : G → ℂ) : Prop :=
  ∀ (a b : G), p a = 1 → q b = 1 → χ (a*b) * χ 1 = χ a * χ b

def joinEquiv (hf : ∀ g h, p g = p h → q g = q h → g = h) :
    p.ker × q.ker ≃* ↥(p.ker ⊔ q.ker : Subgroup G) := by
  let N := p.ker ⊔ q.ker
  let f : p.ker × q.ker →* N :=
    { toFun x := ⟨x.1.val * x.2.val,Subgroup.mul_mem_sup x.1.property x.2.property⟩
      map_one' := Subtype.ext (one_mul _)
      map_mul' := by
        intro x y
        apply Subtype.ext
        change ↑(x.1 * y.1) * ↑(x.2 * y.2) = x.1.val * x.2.val * (y.1.val * y.2.val)
        apply hf <;> simp [MonoidHom.mem_ker.mp x.1.property,MonoidHom.mem_ker.mp x.2.property,
          MonoidHom.mem_ker.mp y.1.property,MonoidHom.mem_ker.mp y.2.property] }
  refine MulEquiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ he
    have ht : a.val * b.val = c.val * d.val := congrArg Subtype.val he
    have hp := congrArg p ht
    have hq := congrArg q ht
    rw [map_mul,map_mul,MonoidHom.mem_ker.mp a.property,MonoidHom.mem_ker.mp c.property,
      one_mul,one_mul] at hp
    rw [map_mul,map_mul,MonoidHom.mem_ker.mp b.property,MonoidHom.mem_ker.mp d.property,
      mul_one,mul_one] at hq
    exact Prod.ext (Subtype.ext (hf _ _ ((MonoidHom.mem_ker.mp a.property).trans
      (MonoidHom.mem_ker.mp c.property).symm) hq))
      (Subtype.ext (hf _ _ hp ((MonoidHom.mem_ker.mp b.property).trans
        (MonoidHom.mem_ker.mp d.property).symm)))
  · intro g
    obtain ⟨a,ha,b,hb,he⟩ := Subgroup.mem_sup_of_normal_right.mp g.property
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext he⟩

theorem separated [Fintype G] (hf : ∀ g h, p g = p h → q g = q h → g = h)
    (τ : Representation ℂ ↥(p.ker ⊔ q.ker : Subgroup G) V) (hi : τ.IsIrreducible)
    {m : ℂ} (ht : ∀ g, χ g.val = m * τ.character g) : Separated p q χ := by
  intro a b ha hb
  let x : p.ker := ⟨a,MonoidHom.mem_ker.mpr ha⟩
  let y : q.ker := ⟨b,MonoidHom.mem_ker.mpr hb⟩
  let e := joinEquiv hf
  have h₁ : (e (x,1)).val = a := mul_one a
  have h₂ : (e (1,y)).val = b := one_mul b
  have h₃ : (e (x,y)).val = a*b := rfl
  have h₄ : χ 1 = m * τ.character 1 := ht 1
  rw [← h₃,ht,h₄,← h₁,← h₂,ht,ht,character_prod τ hi e]
  have hn := (degree_pos τ hi).ne'
  field_simp

variable {Q : Type} [Group Q] {π : G →* Q}

theorem on_line (hc : ∀ x y, χ (x*y*x⁻¹) = χ y) (hn : χ 1 ≠ 0)
    (hs : Separated p q χ) (hk : π.ker = p.ker ⊔ q.ker)
    (T : Subgroup G) (hle : π.ker ≤ T) (ht : ∀ u g : T, π g.val ≠ 1 → π u.val = 1 ∨ π u.val = π g.val) :
    Independent (p.comp T.subtype) (q.comp T.subtype) (fun g => χ g.val) := by
  intro u g
  have hex (v : G) (hv : π v = 1) : ∃ a b, p a = 1 ∧ q b = 1 ∧ a*b = v := by
    have hv' := MonoidHom.mem_ker.mpr hv
    rw [hk] at hv'
    obtain ⟨a,ha,b,hb,he⟩ := Subgroup.mem_sup_of_normal_right.mp hv'
    exact ⟨a,b,MonoidHom.mem_ker.mp ha,MonoidHom.mem_ker.mp hb,he⟩
  by_cases hg : π g.val = 1
  · obtain ⟨a,b,ha,hb,he⟩ := hex g.val hg
    let v := a * (u.val*b*u.val⁻¹)
    have hv : π v = 1 := by
      have hx : π a = 1 := MonoidHom.mem_ker.mp (by
        rw [hk]; exact le_sup_left (a:=p.ker) (b:=q.ker) (MonoidHom.mem_ker.mpr ha))
      have hy : π b = 1 := MonoidHom.mem_ker.mp (by
        rw [hk]; exact le_sup_right (a:=p.ker) (b:=q.ker) (MonoidHom.mem_ker.mpr hb))
      simp [v,hx,hy]
    have hmem : v ∈ T := hle (MonoidHom.mem_ker.mpr hv)
    refine ⟨⟨v,hmem⟩,?_,?_,?_⟩
    · change χ v = χ g.val
      apply mul_right_cancel₀ hn
      rw [← he,hs a b ha hb,hs a _ ha (by simp [hb]),hc]
    · change p v = p (u.val*g.val*u.val⁻¹)
      simp [v,← he,ha]
    · change q v = q g.val
      simp [v,← he,hb]
  obtain ⟨b,hb,hp⟩ : ∃ b, q b = 1 ∧ p (u.val*g.val*u.val⁻¹) = p (b*g.val*b⁻¹) := by
    rcases ht u g hg with hu|hu
    · obtain ⟨a,b,ha,hb,he⟩ := hex u.val hu
      exact ⟨b,hb,by simp [← he,ha]⟩
    obtain ⟨a,b,ha,hb,he⟩ := hex (u.val*g.val⁻¹) (by simp [hu])
    have hd : u.val = a*b*g.val := by rw [he,inv_mul_cancel_right]
    refine ⟨b,hb,?_⟩
    rw [hd,show a*b*g.val*g.val*(a*b*g.val)⁻¹ = a*b*g.val*(a*b)⁻¹ by group]
    simp [ha]
  have hmem : b ∈ T := by
    apply hle
    rw [hk]
    exact le_sup_right (a:=p.ker) (b:=q.ker) (MonoidHom.mem_ker.mpr hb)
  let x : T := ⟨b,hmem⟩
  refine ⟨x*g*x⁻¹,hc b _,hp.symm,?_⟩
  change q (b*g.val*b⁻¹) = q g.val
  simp [hb]

end Lieb.Reduction.Binary
