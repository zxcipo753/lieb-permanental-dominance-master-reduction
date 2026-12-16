module

public import LiebMasterReductionLean.BaseWord
public import LiebMasterReductionLean.CellShifts

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Components
open SignCode Reduction
variable {a b : ℕ} [NeZero a] {J : Type} {G : Subgroup (Perm (Fin b ⊕ J))} (c : Components G)

variable {H : Subgroup (Perm ((Fin b × Fin a) ⊕ J))} (h : H ≤ c.liftGroup a)

variable {U : Subgroup (Perm (Fin a))}

def supported (U : Subgroup (Perm (Fin a))) : Subgroup H where
  carrier := {g | ∃ τ : Word a b, (∀ i, τ i ∈ U) ∧ Subgroup.inclusion h g = c.baseWord a τ}
  one_mem' := ⟨1,fun _ => U.one_mem,by rw [map_one,map_one]⟩
  mul_mem' := by
    rintro g k ⟨τ,ht,he⟩ ⟨υ,hu,hh⟩
    exact ⟨τ*υ,fun i => U.mul_mem (ht i) (hu i),by rw [map_mul,he,hh,map_mul]⟩
  inv_mem' := by
    rintro g ⟨τ,ht,he⟩
    exact ⟨τ⁻¹,fun i => U.inv_mem (ht i),by rw [map_inv,he,map_inv]⟩

instance normal_supported [U.Normal] : (c.supported h U).Normal where
  conj_mem := by
    rintro g ⟨τ,ht,he⟩ k
    obtain ⟨υ,hu,hh⟩ := c.conjugate_base τ ht (Subgroup.inclusion h k)
    exact ⟨υ,hu,by rw [map_mul,map_mul,he,map_inv,hh]⟩

theorem supported_ab (ha : ∀ x y, x ∈ U → y ∈ U → x*y = y*x) :
    ∀ n m : c.supported h U, n*m = m*n := by
  rintro ⟨n,τ,hτ,ht⟩ ⟨m,υ,hυ,hu⟩
  apply Subtype.ext
  apply Subgroup.inclusion_injective h
  change Subgroup.inclusion h (n*m) = Subgroup.inclusion h (m*n)
  rw [map_mul,map_mul,ht,hu,← map_mul,← map_mul]
  exact congrArg (c.baseWord a) (funext fun i => ha _ _ (hτ i) (hυ i))

theorem make_word (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    {τ : Word a b} (ht : ∏ i, Perm.sign (τ i) = 1) :
    ∃ g : H, Subgroup.inclusion h g = c.baseWord a τ := by
  have hu : c.total a (c.baseWord a τ) = 1 := by
    rw [baseWord_apply,← pattern_total]
    simpa only [pattern_apply] using ht
  exact ⟨⟨_,he _ (c.project_apply 1 τ) hu⟩,rfl⟩

theorem make_even (he : ∀ k : c.liftGroup a, c.project a k = 1 → c.total a k = 1 → k.val ∈ H)
    {τ : Word a b} (ht : ∀ i, Cell.even (τ i)) :
    ∃ g : H, Subgroup.inclusion h g = c.baseWord a τ :=
  c.make_word h he (Finset.prod_eq_one fun i _ => ht i)

end Components
end Lieb
