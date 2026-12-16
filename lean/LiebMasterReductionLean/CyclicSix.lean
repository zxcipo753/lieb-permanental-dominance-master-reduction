module
public import LiebMasterReductionLean.PrimePartner

@[expose] public section
noncomputable section
open Equiv MulAction SubMulAction
open scoped Classical Pointwise
namespace Lieb.Reduction
variable {I : Type} [Fintype I] {H : Subgroup (Perm I)} {p : ℕ}

private theorem simultaneous_move {K : Type} [Group K] (a b : MulAut K) :
    ∃ x : K, (a x = x → a = 1) ∧ (b x = x → b = 1) := by
  by_cases h : ∀ x, a x = x
  · have ha : a = 1 := MulEquiv.ext h
    by_cases h' : ∀ x, b x = x
    · exact ⟨1,fun _ => ha,fun _ => MulEquiv.ext h'⟩
    push Not at h'
    obtain ⟨x,hx⟩ := h'
    exact ⟨x,fun _ => ha,fun he => (hx he).elim⟩
  push Not at h
  obtain ⟨x,hx⟩ := h
  by_cases h' : ∀ y, b y = y
  · exact ⟨x,fun he => (hx he).elim,fun _ => MulEquiv.ext h'⟩
  push Not at h'
  obtain ⟨y,hy⟩ := h'
  by_cases hb : b x = x
  · by_cases ha : a y = y
    · refine ⟨x*y,?_,?_⟩
      · rw [map_mul,ha]
        exact fun h => (hx (mul_right_cancel h)).elim
      rw [map_mul,hb]
      exact fun h => (hy (mul_left_cancel h)).elim
    exact ⟨y,fun he => (ha he).elim,fun he => (hy he).elim⟩
  exact ⟨x,fun he => (hx he).elim,fun he => (hb he).elim⟩

private theorem sixth {G : Type} [Group G] (g : G) (h : g^6 = 1)
    (S : Subgroup G) (h₂ : g^2 ∈ S → g^2 = 1) (h₃ : g^3 ∈ S → g^3 = 1)
    (n : ℕ) (hn : g^n ∈ S) : g^n = 1 := by
  have h₁ (hg : g ∈ S) : g = 1 := by
    have h' := h₃ (S.pow_mem hg 3)
    rw [show 3 = 2+1 by decide,pow_succ,h₂ (S.pow_mem hg 2),one_mul] at h'
    exact h'
  have hr : g^n = g^(n%6) := by
    conv => lhs; rw [← Nat.mod_add_div n 6]
    rw [pow_add,pow_mul,h,one_pow,mul_one]
  rw [hr] at hn ⊢
  have hm : n%6 < 6 := Nat.mod_lt _ (by decide)
  generalize n%6 = m at *
  interval_cases m
  · exact pow_zero _
  · rw [pow_one] at hn ⊢; exact h₁ hn
  · exact h₂ hn
  · exact h₃ hn
  · have ht := S.pow_mem hn 2
    rw [← pow_mul,show 4*2 = 6+2 by decide,pow_add,h,one_mul] at ht
    rw [show 4 = 2*2 by decide,pow_mul,h₂ ht,one_pow]
  have ht := S.pow_mem hn 5
  rw [← pow_mul,show 5*5 = 6*4+1 by decide,pow_add,pow_mul,h,one_pow,one_mul,pow_one] at ht
  rw [h₁ ht,one_pow]

theorem cyclic_six_free {C K : Type} [Group C] [Finite C] [IsCyclic C] [Group K]
    (hd : Nat.card C ∣ 6) (f : C →* MulAut K) (hi : Function.Injective f) :
    ∃ x : K, ∀ c : C, f c x = x → c = 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=C)
  obtain ⟨x,h₂,h₃⟩ := simultaneous_move (f (g^2)) (f (g^3))
  let S : Subgroup C :=
    { carrier := {c | f c x = x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change f (a*b) x = x
        rw [map_mul,MulAut.mul_apply,show f b x = x from hb]; exact ha
      inv_mem' := by
        intro a ha
        change f a⁻¹ x = x
        apply (f a).injective
        rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]; exact Eq.symm ha }
  refine ⟨x,fun c hc => ?_⟩
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg c)
  exact sixth g (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard g).trans hd)) S
    (fun h => hi ((h₂ h).trans (map_one f).symm)) (fun h => hi ((h₃ h).trans (map_one f).symm)) n hc

end Lieb.Reduction
