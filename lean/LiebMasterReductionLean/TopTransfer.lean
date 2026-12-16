module

public import LiebMasterReductionLean.PacketKernel

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Transfer
open Reduction
variable {a b d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  {H N : Subgroup (Perm (Letters a b J))}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem factor {A : Pack a b} (hp : A.PosSemidef) :
    ∃ d : ℕ, ∃ X : Lists d a b, Xᴴ * X = A := by
  obtain ⟨Y,hY⟩ := gram_factor hp
  let e := (Fintype.equivFin (Fin b × Fin a)).symm
  refine ⟨_, Y.submatrix e id, ?_⟩
  rw [← hY]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact Equiv.sum_comp e (fun k => star (Y k i) * Y k j)

def contribution (X : Lists d a b) (σ : Perm (Fin b)) := ∏ i, reciprocal X i (σ i)
def amount (X : Lists d a b) (T : Subgroup (Perm (Fin b))) :=
  ∑ σ : Perm (Fin b), @ite ℝ (σ ∈ T) (Classical.propDecidable _) (contribution X σ) 0

theorem amount_le (X : Lists d a b) (T : Subgroup (Perm (Fin b))) :
    amount X T ≤ (Matrix.of (reciprocal X)).permanent := by
  rw [perm_rows]
  apply Finset.sum_le_sum
  intro σ _
  simp only [of_apply]
  split
  · exact le_rfl
  exact Finset.prod_nonneg fun _ _ => reciprocal_nn _ _ _

theorem fiber_bound (ρ : Representation ℂ H V) (p : H →* Perm (Fin b))
    (hh : Upper (base p)) (ha : ∀ g : H, Acts g.val (p g))
    {C : Joint a b J} (hp : C.PosSemidef) (X : Lists d a b) (he : orbitGram C = Xᴴ * X)
    (σ : Perm (Fin b)) :
    ‖(ρ.character 1)⁻¹ * ∑ g : H, (if p g = σ then ρ.character g * term C g.val else 0)‖ ≤
      (@ite ℝ (σ ∈ p.range) (Classical.propDecidable _) (contribution X σ) 0) * (sideGram C).permanent.re := by
  split
  next h =>
    obtain ⟨u,rfl⟩ := h
    rw [fiber_eq]
    refine coset_transfer ρ (base_le p) hh ?_ u _ (ha u) hp X he
    intro n
    let k := Subgroup.inclusion (base_le p) n
    have hk : p k = 1 := (base_iff p k).mp n.property
    exact hk ▸ ha k
  next h =>
    have hn (g) : p g ≠ σ := fun h' => h ⟨g,h'⟩
    simp only [ite_eq_right (hn _),Finset.sum_const_zero,mul_zero,norm_zero,zero_mul,le_refl]

theorem top_bound (ρ : Representation ℂ H V) (p : H →* Perm (Fin b))
    (hh : Upper (base p)) (ha : ∀ g : H, Acts g.val (p g))
    {C : Joint a b J} (hp : C.PosSemidef) (X : Lists d a b) (he : orbitGram C = Xᴴ * X) :
    ‖immanant ρ.character C‖ ≤ amount X p.range * (sideGram C).permanent.re := by
  rw [immanant_split ρ p,amount,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  exact fiber_bound ρ p hh ha hp X he σ

theorem apply_top (ρ : Representation ℂ H V) (p : H →* Perm (Fin b))
    (hh : Upper (base p)) (ha : ∀ g : H, Acts g.val (p g))
    {C : Joint a b J} (hp : C.PosSemidef) (X : Lists d a b) (he : orbitGram C = Xᴴ * X)
    (ht : amount X p.range ≤ (Xᴴ * X).permanent.re) :
    immanant ρ.character C ≤ C.permanent := by
  rw [← he] at ht
  have hs : (sideGram C).PosSemidef := hp.submatrix _
  have ho : (orbitGram C).PosSemidef := hp.submatrix _
  have hb := (top_bound ρ p hh ha hp X he).trans
    (mul_le_mul_of_nonneg_right ht (Complex.nonneg_iff.mp (permanent_nonneg hs)).1)
  have hc := cast_mono hb
  rw [norm_cast (immanant_nonneg ρ hp),Complex.ofReal_mul,real_cast (permanent_nonneg ho),
    real_cast (permanent_nonneg hs)] at hc
  exact hc.trans (cut_sum hp)

end Transfer
end Lieb
