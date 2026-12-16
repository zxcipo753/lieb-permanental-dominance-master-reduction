module

public import LiebMasterReductionLean.PairTransport

/-! Transport relative to a spare fixed pair gives a common frame
for every lift, including lifts of odd permutations. -/
@[expose] public section
noncomputable section
open Equiv
open scoped Classical
namespace Lieb.Reduction.PairTransport
open SignCode
variable {b : ℕ} {G : Type} [Group G] {p : G →* Perm (Fin b)} {s : G → Bits b}
  {N : Subgroup G} [N.Normal]

theorem frame [NeZero b] (hb : 5 ≤ b) (hs : Signs p s) (hc : Covers p N)
    (hu : Uniform p s N) :
    ∃ (v : Bits b) (f : G →* ℤˣ), ∀ g i, f g = v (p g i) * s g i * v i := by
  choose d hd using transport hb hs hc hu
  have chain (i j k : Fin b) : d i k = d j k * d i j := by
    obtain ⟨l,li,lj,lk,_⟩ := spare hb i j k i
    obtain ⟨g,hg,eg,gi,gl,_⟩ := move hb hc li lj li lj
    obtain ⟨h,hh,eh,hj,hl,_⟩ := move hb hc lj lk lj lk
    have e := hd i k (h*g) (N.mul_mem hh hg)
      (by rw [map_mul]; exact Subgroup.mul_mem _ eh eg)
      (by rw [map_mul,Perm.mul_apply,gi,hj]) l li (by rw [map_mul,Perm.mul_apply,gl,hl])
    rw [hs.mul,hs.mul,gi,gl,mul_mul_mul_comm,
      hd j k h hh eh hj l lj hl,hd i j g hg eg gi l li gl] at e
    exact e.symm
  have cov (x : G) (i j : Fin b) : d (p x i) (p x j) = s x j * s x i * d i j := by
    obtain ⟨l,li,lj,_,_⟩ := spare hb i j i j
    obtain ⟨g,hg,eg,gi,gl,_⟩ := move hb hc li lj li lj
    have he (a : Fin b) : p (x*g*x⁻¹) (p x a) = p x (p g a) := by
      rw [map_mul,map_inv,map_mul,Perm.mul_apply,
        show (p x)⁻¹ (p x a) = a from (p x).symm_apply_apply a,Perm.mul_apply]
    have e := hd _ _ (x*g*x⁻¹) (Subgroup.Normal.conj_mem g hg x)
      (by rw [map_mul,map_mul,map_inv]; exact Subgroup.Normal.conj_mem _ eg _)
      ((he i).trans (congrArg (p x) gi)) _ ((p x).injective.ne li)
      ((he l).trans (congrArg (p x) gl))
    rw [← e,hs.conj,hs.conj,gi,gl,← hd i j g hg eg gi l li gl]
    calc
      _ = (s x j * s x i * (s g i * s g l)) * (s x l * s x l) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self,mul_one]
  let v := d 0
  let f (g : G) := v (p g 0) * s g 0 * v 0
  have hdv (i j) : d i j = v j * v i := by
    unfold v
    rw [chain 0 i j,mul_assoc,Int.units_mul_self,mul_one]
  have hf (g : G) (i : Fin b) : f g = v (p g i) * s g i * v i := by
    have e := cov g 0 i
    rw [hdv,hdv] at e
    apply mul_right_cancel (b:=v (p g i))
    unfold f
    calc
      _ = (v (p g i) * v (p g 0)) * (s g 0 * v 0) := by ac_rfl
      _ = (s g 0 * s g 0) * (v 0 * v 0) * (s g i * v i) := by rw [e]; ac_rfl
      _ = (v (p g i) * v (p g i)) * (s g i * v i) := by simp only [Int.units_mul_self,one_mul]
      _ = _ := by ac_rfl
  refine ⟨v,⟨⟨f,?_⟩,?_⟩,hf⟩
  · simp [f,hs.one,Int.units_mul_self]
  intro g h
  change f (g*h) = f g * f h
  rw [hf (g*h) 0,hf g (p h 0),hf h 0,map_mul,Perm.mul_apply,hs.mul]
  symm
  calc
    _ = (v (p g (p h 0)) * (s g (p h 0) * s h 0) * v 0) * (v (p h 0) * v (p h 0)) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self,mul_one]

end Lieb.Reduction.PairTransport
