module

public import LiebMasterReductionLean.HookMinor

/-!
# Hook characters with at most half the letters below the first row

Sum the deficits on consecutive levels of the Boolean lattice. A subset
has more extensions than an extension has predecessors up to the middle.
The hook recurrence then preserves nonnegative deficit.
-/

@[expose] public section
noncomputable section
open Equiv Matrix Finset
open scoped Classical ComplexOrder
namespace Lieb.Reduction.Hook

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} {k : ℕ}

theorem incidence (f : Finset I → ℂ) (k : ℕ) :
    ∑ s ∈ univ.powersetCard k, ∑ i ∈ sᶜ, f (insert i s) =
      ((k+1 : ℕ) : ℂ) * ∑ s ∈ univ.powersetCard (k+1), f s := by
  have h (i : I) :
      ∑ s ∈ univ.powersetCard k, (if i ∉ s then f (insert i s) else 0) =
      ∑ t ∈ univ.powersetCard (k+1), (if i ∈ t then f t else 0) := by
    rw [← sum_filter,← sum_filter]
    refine sum_bij (fun s _ => insert i s) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      obtain ⟨hs,hi⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_insert_of_notMem hi,(mem_powersetCard.mp hs).2]⟩,mem_insert_self ..⟩
    · intro s hs t ht he
      have hh := congrArg (fun u : Finset I => u.erase i) he
      simpa [(mem_filter.mp hs).2,(mem_filter.mp ht).2] using hh
    · intro t ht
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      exact ⟨t.erase i,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem hi,(mem_powersetCard.mp ht).2,Nat.add_sub_cancel]⟩,
        notMem_erase _ _⟩,insert_erase hi⟩
  have hc (s : Finset I) : sᶜ = univ.filter (· ∉ s) := by ext; simp
  simp_rw [hc,sum_filter]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp hs).2]

def loss (A : Matrix I I ℂ) (k : ℕ) :=
  ∑ s ∈ univ.powersetCard k, (A.permanent - value A s)

theorem loss_nonneg (hp : A.PosSemidef) (k : ℕ) : 0 ≤ loss A k :=
  sum_nonneg fun s _ => sub_nonneg.mpr (value_le hp s)

theorem loss_step (hp : A.PosSemidef) (hk : 2*k+1 ≤ Fintype.card I) :
    loss A k ≤ loss A (k+1) := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.succ_pos k) : (0:ℂ) < ↑(k+1 : ℕ))).mp
  unfold loss
  rw [← incidence (fun s => A.permanent - value A s),mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hc : k+1 ≤ sᶜ.card := by
    rw [card_compl,(mem_powersetCard.mp hs).2]
    omega
  refine le_trans ?_ (sum_le_sum (s := sᶜ) fun i hi =>
    sub_le_sub_left (value_step hp (mem_compl.mp hi)) A.permanent)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sub_nonneg.mpr (value_le hp s))

def deficit (A : Matrix I I ℂ) (k : ℕ) :=
  character k (1 : Perm I) * A.permanent - ∑ g, character k g * term A g

theorem loss_eq (A : Matrix I I ℂ) (k : ℕ) :
    loss A k = exterior k (1 : Perm I) * A.permanent - ∑ g, exterior k g * term A g := by
  rw [exterior_one,exterior_sum,loss,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_powersetCard,card_univ]

theorem deficit_succ (A : Matrix I I ℂ) (k : ℕ) :
    deficit A (k+1) = loss A (k+1) - deficit A k := by
  rw [loss_eq]
  simp only [deficit,character,sub_mul,sum_sub_distrib]
  ring

theorem deficit_bounds (hp : A.PosSemidef) (hk : 2*k ≤ Fintype.card I + 1) :
    0 ≤ deficit A k ∧ deficit A k ≤ loss A k := by
  induction k with
  | zero =>
    have he : deficit A 0 = loss A 0 := by rw [loss_eq]; rfl
    rw [he]
    exact ⟨loss_nonneg hp _,le_rfl⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    rw [deficit_succ]
    exact ⟨sub_nonneg.mpr (h₂.trans (loss_step hp (by omega))),sub_le_self _ h₁⟩

theorem upper (hp : A.PosSemidef) (hk : 2*k ≤ Fintype.card I + 1) :
    ∑ g, character k g * term A g ≤ character k (1 : Perm I) * A.permanent :=
  sub_nonneg.mp (deficit_bounds hp hk).1

theorem symmetric {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (⊤ : Subgroup (Perm I)) V} (hi : ρ.IsIrreducible)
    (hp : A.PosSemidef) (hk : 2*k ≤ Fintype.card I + 1)
    (hc : ∀ g, ρ.character g = character k g.val) :
    immanant ρ.character A ≤ A.permanent := by
  rw [immanant,inv_mul_le_iff₀ (Inertia.degree_pos ρ hi)]
  simp_rw [hc]
  exact (Equiv.sum_comp Subgroup.topEquiv.toEquiv (fun g => character k g * term A g)).trans_le
    (upper hp hk)

end Lieb.Reduction.Hook
