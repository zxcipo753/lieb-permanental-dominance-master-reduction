module

public import LiebMasterReductionLean.TripleEdges

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Three
open Real Reduction

def laplace (x y z : ℝ) (u : ℂ) : Square 3 :=
  !![(x:ℂ)+z+u+star u,-((x:ℂ)+u),-((z:ℂ)+star u);
      -((x:ℂ)+star u),(x:ℂ)+y+u+star u,-((y:ℂ)+u);
      -((z:ℂ)+u),-((y:ℂ)+star u),(z:ℂ)+y+u+star u]

theorem lift {x y z : ℝ} {u : ℂ} (h : (kernel x y z u).PosSemidef) :
    (laplace x y z u).PosSemidef := by
  let T : Matrix (Fin 2) (Fin 3) ℂ := !![1,0,-1;0,1,-1]
  have he : laplace x y z u = Tᴴ * kernel x y z u * T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,T,kernel,laplace] <;> ring
  rw [he]
  exact h.conjTranspose_mul_mul_same _

def outcome (L : Square 3) (g : Perm (Fin 3)) := ∑ i, L i (g i)

theorem positive_outcome {L : Square 3} (h : L.PosSemidef) : Positive (outcome L) := by
  have he (g k : Perm (Fin 3)) : outcome L (k*g⁻¹) = ∑ i, L (g i) (k i) := by
    unfold outcome
    rw [← Equiv.sum_comp g (fun i => L i ((k*g⁻¹) i))]
    simp
  have hh : (Matrix.of fun g k : Perm (Fin 3) => outcome L (k*g⁻¹)) =
      ∑ i, L.submatrix (fun g : Perm (Fin 3) => g i) (fun g => g i) := by
    ext g k
    simp only [Matrix.of_apply,he,Matrix.sum_apply,Matrix.submatrix_apply]
  unfold Positive
  rw [hh]
  exact posSemidef_sum _ fun _ _ => h.submatrix _

def parity := signCast.comp (Perm.sign (α := Fin 3))

theorem unit_star (z : ℤˣ) : signCast z⁻¹ = star (signCast z) := by
  rcases Int.units_eq_one_or z with h|h <;> subst z <;> simp [signCast]

theorem positive_parity : Positive parity := by
  have he : (Matrix.of fun g k : Perm (Fin 3) => parity (k*g⁻¹)) =
      Matrix.vecMulVec (star (fun g => parity g)) (fun g => parity g) := by
    ext g k
    rw [Matrix.of_apply,parity,MonoidHom.comp_apply,map_mul,map_inv,map_mul,unit_star,mul_comm]
    rfl
  unfold Positive
  rw [he]
  simpa only [star_star] using Matrix.posSemidef_vecMulVec_self_star (star (fun g => parity g))

end Three
end Lieb
