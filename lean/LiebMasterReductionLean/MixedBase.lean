module
public import LiebMasterReductionLean.SevenStabilizer

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

variable {i j : I}

omit [Fintype I] in
theorem opposite_faithful (he : (orbit H i)ᶜ = orbit H j)
    {g : H} (hi : orbitAction H i g = 1) (hj : orbitAction H j g = 1) : g = 1 := by
  apply Subtype.ext
  apply Perm.ext
  intro x
  by_cases h : x ∈ orbit H i
  · exact congrArg Subtype.val (DFunLike.congr_fun hi ⟨x,h⟩)
  exact congrArg Subtype.val (DFunLike.congr_fun hj ⟨x,he ▸ (show x ∈ (orbit H i)ᶜ from h)⟩)

theorem mixed_base (he : (orbit H i)ᶜ = orbit H j)
    (h7 : Nat.card (orbit H i) = 7) (hr : RegularNormal (orbitAction H i).range)
    {q : (orbitAction H j).range →* (orbitAction H i).range}
    (hq : q.comp (orbitAction H j).rangeRestrict = (orbitAction H i).rangeRestrict)
    (hb : ∀ y : orbit H j, Function.Bijective fun u : q.ker => u.val.val y) :
    ∃ (x : orbit H i) (y z : orbit H j),
      Determines H ![x.val,y.val,z.val] := by
  obtain ⟨N,hN,x,hx⟩ := hr
  let y : orbit H j := ⟨j,mem_orbit_self j⟩
  let S := stabilizer H x.val ⊓ stabilizer H y.val
  let r := (orbitAction H i).rangeRestrict.comp S.subtype
  let t := (orbitAction H j).rangeRestrict.comp S.subtype
  have eq (c : S) : q (t c) = r c := DFunLike.congr_fun hq c.val
  have it : Function.Injective t := by
    apply (injective_iff_map_eq_one _).mpr
    intro c hc
    have hh := eq c
    rw [hc,map_one] at hh
    exact Subtype.ext (opposite_faithful he (g:=c.val)
      (congrArg Subtype.val hh.symm) (congrArg Subtype.val hc))
  have fy (c : S) : (t c).val y = y := Subtype.ext (mem_stabilizer_iff.mp c.property.2)
  have ir : Function.Injective r := by
    apply (injective_iff_map_eq_one _).mpr
    intro c hc
    apply it
    rw [map_one]
    have hh : t c ∈ q.ker := MonoidHom.mem_ker.mpr ((eq c).trans hc)
    exact congrArg Subtype.val ((hb y).1 (a₁:=⟨t c,hh⟩) (a₂:=1) (fy c))
  have fx (c : S) : (r c).val x = x := Subtype.ext (mem_stabilizer_iff.mp c.property.1)
  obtain ⟨hcy,hd⟩ := seven_stabilizer r ir hx fx h7
  obtain ⟨z,hz⟩ := extra_point t it (hb y) fy hd
  refine ⟨x,y,z,?_⟩
  intro a b hab
  let g := b⁻¹ * a
  have hg (k : Fin 3) : g.val (![x.val,y.val,z.val] k) = ![x.val,y.val,z.val] k := by
    change b.val⁻¹ (a.val _) = _
    rw [show a.val (![x.val,y.val,z.val] k) = b.val _ from congrFun hab k]
    exact b.val.symm_apply_apply _
  have hs : g ∈ S := ⟨mem_stabilizer_iff.mpr (hg 0),mem_stabilizer_iff.mpr (hg 1)⟩
  exact (inv_mul_eq_one.mp (show b⁻¹ * a = 1 from congrArg Subtype.val
    (hz ⟨g,hs⟩ (Subtype.ext (hg 2))))).symm

end Lieb.Reduction
