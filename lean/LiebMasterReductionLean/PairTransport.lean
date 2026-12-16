module

public import LiebMasterReductionLean.SwapOrbits

/-! The signs on two fixed pairs agree for even lifts with constant kernel. -/
@[expose] public section
noncomputable section
open Equiv
open scoped Classical
namespace Lieb.Reduction.PairTransport
open SignCode
variable {b : ℕ} {G : Type} [Group G] {p : G →* Perm (Fin b)} {s : G → Bits b}

structure Signs (p : G →* Perm (Fin b)) (s : G → Bits b) : Prop where
  one : ∀ i, s 1 i = 1
  mul : ∀ g h i, s (g*h) i = s g (p h i) * s h i

theorem Signs.inv (hs : Signs p s) (g : G) (i : Fin b) : s g⁻¹ (p g i) = s g i := by
  apply mul_right_cancel (b := s g i)
  rw [← hs.mul,inv_mul_cancel,hs.one,Int.units_mul_self]

theorem Signs.conj (hs : Signs p s) (g h : G) (i : Fin b) :
    s (g*h*g⁻¹) (p g i) = s g (p h i) * s h i * s g i := by
  rw [hs.mul,hs.inv,map_inv,show (p g)⁻¹ (p g i) = i from (p g).symm_apply_apply i,hs.mul]

variable {N : Subgroup G}
def Covers (p : G →* Perm (Fin b)) (N : Subgroup G) : Prop :=
  alternatingGroup (Fin b) ≤ N.map p

def Uniform (p : G →* Perm (Fin b)) (s : G → Bits b) (N : Subgroup G) : Prop :=
  ∀ x ∈ N, p x = 1 → ∀ i j, s x i = s x j

theorem fixed (hs : Signs p s) (hc : Covers p N) (hu : Uniform p s N)
    {g : G} (hg : g ∈ N) (he : p g ∈ alternatingGroup (Fin b))
    {i j : Fin b} (hi : p g i = i) (hj : p g j = j) : s g i = s g j := by
  let L : Subgroup G :=
    { carrier := {x | x ∈ N ∧ p x i = i ∧ p x j = j ∧ s x i = s x j}
      one_mem' := ⟨N.one_mem, by simp, by simp, by rw [hs.one,hs.one]⟩
      mul_mem' := by
        rintro x y ⟨hx,xi,xj,xe⟩ ⟨hy,yi,yj,ye⟩
        exact ⟨N.mul_mem hx hy,by rw [map_mul,Perm.mul_apply,yi,xi],
          by rw [map_mul,Perm.mul_apply,yj,xj],by rw [hs.mul,hs.mul,yi,yj,xe,ye]⟩
      inv_mem' := by
        rintro x ⟨hx,xi,xj,xe⟩
        refine ⟨N.inv_mem hx,by rw [map_inv,Perm.inv_eq_iff_eq,xi],
          by rw [map_inv,Perm.inv_eq_iff_eq,xj],?_⟩
        simpa only [xi,xj] using (hs.inv x i).trans (xe.trans (hs.inv x j).symm) }
  let t := Finset.univ.erase i |>.erase j
  have ht (k : Fin b) : k ∈ t ↔ k ≠ j ∧ k ≠ i := by simp [t]
  have hsub : (alternatingGroup.ofSubtype t).range ≤
      (L.map p).subgroupOf (alternatingGroup (Fin b)) := by
    rw [MonoidHom.range_eq_map,← alternatingGroup.closure_isThreeCycles_eq_top,
      MonoidHom.map_closure,Subgroup.closure_le]
    rintro _ ⟨a,ha,rfl⟩
    let u := alternatingGroup.ofSubtype t a
    obtain ⟨x,hx,hpx⟩ := hc u.property
    have hf (k : Fin b) (hk : k ∉ t) : p x k = k := by
      rw [hpx]
      by_contra hn
      exact hk ((alternatingGroup.mem_range_ofSubtype_iff t u).mp ⟨a,rfl⟩
        (Perm.mem_supportFinset_iff.mpr hn))
    have xi := hf i (by simp [ht])
    have xj := hf j (by simp [ht])
    have h3 : p (x*x*x) = 1 := by
      have horder := Perm.IsThreeCycle.orderOf (show a.val.IsThreeCycle from ha)
      have hpow : a^3 = 1 := Subtype.ext (show a.val^3 = 1 from horder ▸ pow_orderOf_eq_one a.val)
      rw [← sq,← pow_succ,map_pow,hpx]
      exact congrArg Subtype.val ((map_pow (alternatingGroup.ofSubtype t) a 3).symm.trans
        (by rw [hpow,map_one]))
    have h := hu _ (N.mul_mem (N.mul_mem hx hx) hx) h3 i j
    simp only [hs.mul,xi,xj,Int.units_mul_self,one_mul] at h
    exact ⟨x,⟨hx,xi,xj,h⟩,hpx⟩
  have hm : (⟨p g,he⟩ : alternatingGroup (Fin b)) ∈ (alternatingGroup.ofSubtype t).range := by
    rw [alternatingGroup.mem_range_ofSubtype_iff]
    intro k hk
    have hn : p g k ≠ k := Perm.mem_supportFinset_iff.mp hk
    exact (ht k).mpr ⟨fun e => hn (e.symm ▸ hj),fun e => hn (e.symm ▸ hi)⟩
  obtain ⟨x,hx,hpx⟩ := show p g ∈ L.map p from hsub hm
  have h := hu (x⁻¹*g) (N.mul_mem (N.inv_mem hx.1) hg)
    (by rw [map_mul,map_inv,hpx,inv_mul_cancel]) i j
  rw [hs.mul,hs.mul,← hpx,hs.inv,hs.inv,hx.2.2.2] at h
  exact mul_left_cancel h

theorem spare (hb : 5 ≤ b) (i j k l : Fin b) :
    ∃ m : Fin b, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  have h : ({i,j,k,l} : Finset (Fin b)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card (t:=Finset.univ)
    (h.trans_lt (by simp; omega))
  exact ⟨m,by simpa using hm⟩

theorem move (hb : 5 ≤ b) (hc : Covers p N) {i j k l : Fin b}
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    ∃ g ∈ N, p g ∈ alternatingGroup (Fin b) ∧ p g i = j ∧ p g k = k ∧ p g l = l := by
  by_cases h : i = j
  · exact ⟨1,N.one_mem,by rw [map_one]; exact Subgroup.one_mem _,by simp [h],by simp,by simp⟩
  obtain ⟨m,mi,mj,mk,ml⟩ := spare hb i j k l
  have he : swap i j * swap j m ∈ alternatingGroup (Fin b) := by
    change Perm.sign _ = 1
    rw [map_mul,Perm.sign_swap h,Perm.sign_swap mj.symm,neg_mul_neg,one_mul]
  obtain ⟨g,hg,hp⟩ := hc he
  refine ⟨g,hg,hp.symm ▸ he,?_,?_,?_⟩
  · rw [hp,Perm.mul_apply,swap_apply_of_ne_of_ne h mi.symm,swap_apply_left]
  · rw [hp,Perm.mul_apply,swap_apply_of_ne_of_ne kj mk.symm,swap_apply_of_ne_of_ne ki kj]
  rw [hp,Perm.mul_apply,swap_apply_of_ne_of_ne lj ml.symm,swap_apply_of_ne_of_ne li lj]

theorem compare (hs : Signs p s) (hc : Covers p N) (hu : Uniform p s N)
    {g h : G} (hg : g ∈ N) (hh : h ∈ N)
    (eg : p g ∈ alternatingGroup (Fin b)) (eh : p h ∈ alternatingGroup (Fin b))
    {i k : Fin b} (hi : p g i = p h i) (hk : p g k = p h k) :
    s g i * s g k = s h i * s h k := by
  have he := fixed hs hc hu (N.mul_mem (N.inv_mem hh) hg)
    (by rw [map_mul,map_inv]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ eh) eg)
    (i:=i) (j:=k) (by rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_eq_iff_eq,hi])
    (by rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_eq_iff_eq,hk])
  rw [hs.mul,hs.mul,hi,hk,hs.inv,hs.inv] at he
  calc
    _ = s h i * (s h i * s g i) * s g k := by rw [← mul_assoc,Int.units_mul_self,one_mul]
    _ = _ := by rw [he,mul_assoc,mul_assoc,Int.units_mul_self,mul_one]

theorem transport (hb : 5 ≤ b) (hs : Signs p s) (hc : Covers p N) (hu : Uniform p s N)
    (i j : Fin b) :
    ∃ d : ℤˣ, ∀ g ∈ N, p g ∈ alternatingGroup (Fin b) → p g i = j →
      ∀ k, k ≠ i → p g k = k → s g i * s g k = d := by
  obtain ⟨l,li,lj,_,_⟩ := spare hb i j i j
  obtain ⟨h,hh,eh,hi,hl,_⟩ := move hb hc li lj li lj
  refine ⟨s h i * s h l,?_⟩
  intro g hg eg gi k ki gk
  have kj : k ≠ j := fun e => ki ((p g).injective (gk.trans (e.trans gi.symm)))
  obtain ⟨u,hu',eu,ui,uk,ul⟩ := move hb hc ki kj li lj
  rw [compare hs hc hu hg hu' eg eu (gi.trans ui.symm) (gk.trans uk.symm),
    fixed hs hc hu hu' eu uk ul]
  exact compare hs hc hu hu' hh eu eh (ui.trans hi.symm) (ul.trans hl.symm)

end Lieb.Reduction.PairTransport
