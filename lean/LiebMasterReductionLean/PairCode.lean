module

public import LiebMasterReductionLean.PairTransport

/-! A nonconstant binary kernel contains every even word.
Use one three-cycle first, then move one end of the resulting pair. -/
@[expose] public section
noncomputable section
open Equiv
open scoped Classical
namespace Lieb.Reduction.PairTransport
open SignCode
variable {b : ℕ} {G : Type} [Group G] {p : G →* Perm (Fin b)} {s : G → Bits b}
  {N : Subgroup G}

def code (p : G →* Perm (Fin b)) (s : G → Bits b) (hs : Signs p s) (N : Subgroup G) :
    Subgroup (Bits b) where
  carrier := {w | ∃ g ∈ N, p g = 1 ∧ s g = w}
  one_mem' := ⟨1,N.one_mem,map_one _,funext hs.one⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,pg,rfl⟩ ⟨h,hh,ph,rfl⟩
    exact ⟨g*h,N.mul_mem hg hh,by rw [map_mul,pg,ph,one_mul],
      funext fun i => by rw [hs.mul,ph,Perm.one_apply,Pi.mul_apply]⟩
  inv_mem' := by
    rintro _ ⟨g,hg,pg,rfl⟩
    refine ⟨g⁻¹,N.inv_mem hg,by rw [map_inv,pg,inv_one],?_⟩
    funext i
    rw [Pi.inv_apply,show (s g i)⁻¹ = s g i from inv_eq_of_mul_eq_one_right (Int.units_mul_self _)]
    simpa only [pg,Perm.one_apply] using hs.inv g i

theorem shuffle (hs : Signs p s) {w : Bits b} (hw : w ∈ code p s hs N)
    {x : G} (hx : x ∈ N) : ∃ v ∈ code p s hs N, ∀ i, v (p x i) = w i := by
  obtain ⟨g,hg,pg,rfl⟩ := hw
  refine ⟨s (x*g*x⁻¹),⟨_,N.mul_mem (N.mul_mem hx hg) (N.inv_mem hx),
    by rw [map_mul,map_mul,map_inv,pg,mul_one,mul_inv_cancel],rfl⟩,?_⟩
  intro i
  rw [hs.conj,pg,Perm.one_apply,mul_comm (s x i),mul_assoc,Int.units_mul_self,mul_one]

theorem first_pair (hs : Signs p s) (hc : Covers p N)
    {w : Bits b} (hw : w ∈ code p s hs N) {i j k : Fin b}
    (hij : w i ≠ w j) (hjk : w j = w k) (jk : j ≠ k) : pair i j ∈ code p s hs N := by
  have ij : i ≠ j := fun h => hij (congrArg w h)
  have ik : i ≠ k := fun h => hij ((congrArg w h).trans hjk.symm)
  have hh : swap i j * swap j k ∈ alternatingGroup (Fin b) := by
    change Perm.sign _ = 1
    rw [map_mul,Perm.sign_swap ij,Perm.sign_swap jk,neg_mul_neg,one_mul]
  obtain ⟨x,hx,px⟩ := hc hh
  obtain ⟨v,hv,h⟩ := shuffle hs hw hx
  have he : w i * w j = -1 := by
    rcases Int.units_eq_one_or (w i) with hi|hi <;>
      rcases Int.units_eq_one_or (w j) with hj|hj <;> rw [hi,hj] <;> first | decide | exact (hij (hi.trans hj.symm)).elim
  have hvw : v * w = pair i j := by
    funext t
    rw [Pi.mul_apply,pair,Pi.mul_apply,value,value]
    simp only [px,Perm.mul_apply] at h
    by_cases hi : t = i
    · subst t
      have hi' := h k
      rw [swap_apply_right,swap_apply_right,← hjk] at hi'
      rw [hi',ite_eq_left rfl,ite_eq_right ij,mul_one,mul_comm,he]
    by_cases hj : t = j
    · subst t
      have hj' := h i
      rw [swap_apply_of_ne_of_ne ij ik,swap_apply_left] at hj'
      rw [hj',ite_eq_left rfl,ite_eq_right hi,one_mul,he]
    rw [ite_eq_right hi,ite_eq_right hj,one_mul]
    by_cases hk : t = k
    · subst t
      have hk' := h j
      rw [swap_apply_left,swap_apply_of_ne_of_ne hi hj,hjk] at hk'
      rw [hk',Int.units_mul_self]
    have ht := h t
    rw [swap_apply_of_ne_of_ne hj hk,swap_apply_of_ne_of_ne hi hj] at ht
    rw [ht,Int.units_mul_self]
  exact hvw ▸ (code p s hs N).mul_mem hv hw

theorem all_even (hb : 5 ≤ b) (hs : Signs p s) (hc : Covers p N)
    (hu : ¬ Uniform p s N) (v : Bits b) (hv : ∏ i, v i = 1) :
    ∃ g ∈ N, p g = 1 ∧ s g = v := by
  unfold Uniform at hu
  push Not at hu
  obtain ⟨g,hg,pg,i,j,hn⟩ := hu
  have ij : i ≠ j := fun h => hn (congrArg (s g) h)
  obtain ⟨k,ki,kj,_,_⟩ := spare hb i j i j
  have hw : s g ∈ code p s hs N := ⟨g,hg,pg,rfl⟩
  have hp : pair i j ∈ code p s hs N := by
    by_cases h : s g j = s g k
    · exact first_pair hs hc hw hn h kj.symm
    have h' : s g i = s g k := by
      have := Int.units_eq_one_or (s g i)
      have := Int.units_eq_one_or (s g j)
      have := Int.units_eq_one_or (s g k)
      grind
    rw [show pair i j = pair j i from mul_comm _ _]
    exact first_pair hs hc hw hn.symm h' ki.symm
  apply generate (code p s hs N) j _ hv
  intro l
  by_cases h : j = l
  · rw [h,pair_self]; exact Subgroup.one_mem _
  obtain ⟨x,hx,_,xi,xj,_⟩ := move hb hc ij.symm h ij.symm h
  obtain ⟨u,hu,he⟩ := shuffle hs hp hx
  suffices u = pair l j by rwa [← this]
  funext a
  obtain ⟨t,rfl⟩ := (p x).surjective a
  rw [he,← permute (p x) i j t,xi,xj]

end Lieb.Reduction.PairTransport
