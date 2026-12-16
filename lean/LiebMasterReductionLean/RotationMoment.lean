module

public import LiebMasterReductionLean.GaussianBound

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Tilt
open Panels Real MeasureTheory Set Filter Topology

def reflect (u : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := u * star z
  map_add' := by intro z w; rw [star_add,mul_add]
  map_smul' := by
    intro a z
    simp [Complex.real_smul,mul_left_comm]

theorem reflect_integral {u : ℂ} (hu : ‖u‖ = 1) (g : ℂ → ℂ) :
    (∫ z : ℂ, g (u * star z)) = ∫ z, g z := by
  have he : Function.Involutive (reflect u) := by
    intro z
    change u * star (u * star z) = z
    rw [star_mul,star_star,mul_comm z,← mul_assoc,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  obtain ⟨hm,hi⟩ := volume_involution _ he
  exact hm.integral_comp hi g

theorem rotate_integral {u : ℂ} (hu : ‖u‖ = 1) (g : ℂ → ℂ) :
    (∫ z : ℂ, g (u*z)) = ∫ z, g z := by
  rw [← reflect_integral hu g]
  simpa only [one_mul] using
    (reflect_integral (norm_one (α := ℂ)) (fun z => g (u*z))).symm

theorem separate_powers_lt {m n : ℕ} (h : m < n) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^m ≠ u^n := by
  let k := n-m
  have hk : k ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt h)
  let u := Complex.exp ((↑(π / (k:ℝ)) : ℂ) * Complex.I)
  have he : u^k = -1 := by
    unfold u
    rw [← Complex.exp_natCast_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hk : (k:ℂ) ≠ 0),Complex.exp_pi_mul_I]
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨u,hu,?_⟩
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  conv_rhs => rw [show n=m+k by unfold k; omega,pow_add,he]
  intro hh
  have := mul_left_cancel₀ (pow_ne_zero m hn) ((mul_one _).trans hh)
  norm_num at this

theorem separate_powers {m n : ℕ} (h : m ≠ n) : ∃ u : ℂ, ‖u‖ = 1 ∧ u^m ≠ u^n := by
  rcases lt_or_gt_of_ne h with hl|hl
  · exact separate_powers_lt hl
  obtain ⟨u,hu,he⟩ := separate_powers_lt hl
  exact ⟨u,hu,Ne.symm he⟩

def monomial (m n : ℕ) (z : ℂ) : ℂ := z^m * (star z)^n * (weight z : ℂ)

theorem monomial_integrable (m n : ℕ) : Integrable (monomial m n) := by
  refine Integrable.mono' ((radial_moment m).1.add (radial_moment n).1) ?_ ?_
  · have hc : Continuous (monomial m n) :=
      ((continuous_id.pow _).mul (continuous_id.star.pow _)).mul weight_cont.ofReal
    exact hc.aestronglyMeasurable
  filter_upwards with z
  simp only [monomial,Pi.add_apply,norm_mul,norm_pow,norm_star,
    Complex.norm_real,Real.norm_of_nonneg (weight_pos z).le,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (weight_pos z).le
  rw [pow_right_comm ‖z‖ 2 m,pow_right_comm ‖z‖ 2 n]
  nlinarith [sq_nonneg (‖z‖^m - ‖z‖^n)]

theorem scalar_wick (m n : ℕ) :
    (∫ z, monomial m n z) = if m = n then ↑m.factorial else (0:ℂ) := by
  split
  next h =>
    subst n
    have he (z : ℂ) : monomial m m z = ↑((‖z‖^2)^m * weight z) := by
      rw [monomial,← mul_pow,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul,Complex.ofReal_pow _ m]
    simp_rw [he]
    rw [integral_complex_ofReal,(radial_moment m).2,Complex.ofReal_natCast]
  next h =>
    obtain ⟨u,hu,he⟩ := separate_powers h
    have h₀ : u * star u = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
      norm_num
    have ht (z : ℂ) : u^n * monomial m n (u*z) = u^m * monomial m n z := by
      have hw : weight (u*z) = weight z := by rw [weight,weight,norm_mul,hu,one_mul]
      rw [monomial,monomial,hw,mul_pow,star_mul,mul_pow]
      have hh : u^n * (star u)^n = 1 := by rw [← mul_pow,h₀,one_pow]
      linear_combination (u^m * z^m * star z ^ n * (weight z : ℂ)) * hh
    have hh := congrArg (fun f : ℂ → ℂ => ∫ z, f z) (funext ht)
    rw [integral_const_mul,integral_const_mul,rotate_integral hu] at hh
    exact (mul_eq_mul_right_iff.mp hh).resolve_left (Ne.symm he)

end Tilt
end Lieb
