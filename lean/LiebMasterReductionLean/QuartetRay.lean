module

public import LiebMasterReductionLean.SpectralMin

@[expose] public section
noncomputable section
open Equiv Matrix
open scoped ComplexOrder Classical
namespace Lieb


namespace Quartet

def ray (e : Edges) (t : ℝ) : Edges :=
  ⟨t*e.p,t*e.q,t*e.r,t*e.a,t*e.b,t*e.c⟩

theorem edge_relation {G B : Square 4} {t : ℝ}
    (h : ∀ i j, i ≠ j → G i j = (t:ℂ) * B i j) :
    readEdges G = ray (readEdges B) t := by
  simp only [readEdges,ray,h 0 1 (by decide),h 0 2 (by decide),h 0 3 (by decide),
    h 2 3 (by decide),h 1 3 (by decide),h 1 2 (by decide)]

theorem ray_S (e : Edges) (t : ℝ) : S (ray e t) = t^2 * S e := by
  simp only [S,N,ray,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem ray_T (e : Edges) (t : ℝ) : T (ray e t) = ↑(t^3) * T e := by
  simp only [T,ray,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem ray_H (e : Edges) (t : ℝ) : H (ray e t) = t^4 * H e := by
  have h : cycles (ray e t) = ↑(t^4) * cycles e := by
    simp only [cycles,ray,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  rw [H,H,h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem energy_le {e : Edges} (hp : (corr e).PosSemidef) : S e ≤ 6 := by
  have h := psd_edge hp
  have a := h 0 1
  have b := h 0 2
  have c := h 0 3
  have d := h 2 3
  have f := h 1 3
  have g := h 1 2
  norm_num [corr] at a b c d f g
  unfold S N
  linarith only [pow_le_one₀ (norm_nonneg _) a (n := 2),
    pow_le_one₀ (norm_nonneg _) b (n := 2),
    pow_le_one₀ (norm_nonneg _) c (n := 2),
    pow_le_one₀ (norm_nonneg _) d (n := 2),
    pow_le_one₀ (norm_nonneg _) f (n := 2),
    pow_le_one₀ (norm_nonneg _) g (n := 2)]

/-- On a ray from the identity the quadratic term controls the
quartic term, so the comparison on the singular boundary suffices. -/
theorem ray_ordinary {e : Edges} (hp : (corr e).PosSemidef) (hd : (corr e).det = 0)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) {χ : A4 →* ℂ} (hn : χ ≠ 1) :
    (lineSum χ (corr (ray e t))).re ≤ (corr (ray e t)).permanent.re := by
  have he := sub_nonneg.mpr (safe_ordinary (singular_safe hp hd) hn)
  rw [deficit _ hn] at he
  have hh : H e ≤ S e := by
    nlinarith only [(cycle_bounds e).2,S_nonneg e,energy_le hp]
  have he' : 0 ≤ S e - t*H e := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hh ht).trans (mul_le_of_le_one_left (S_nonneg e) hu))
  rw [← sub_nonneg,deficit _ hn,ray_S,ray_T,ray_H,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  linarith only [mul_nonneg (pow_nonneg ht 3) he,
    mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hu)) he']

theorem ordinary_unit {G : Square 4} (hp : G.PosSemidef) (hu : ∀ i, G i i = 1)
    {χ : A4 →* ℂ} (hn : χ ≠ 1) : (lineSum χ G).re ≤ G.permanent.re := by
  rcases spectral_ray hp hu with h|⟨B,t,ht,ht',hB,hb,hd,he⟩
  · rw [← sub_nonneg,← corr_read hp.isHermitian hu,deficit _ hn,h]
    norm_num [readEdges,S,N,T,H,cycles,Matrix.one_apply]
  have hb' := corr_read hB.isHermitian hb
  rw [← corr_read hp.isHermitian hu,edge_relation he]
  exact ray_ordinary (hb' ▸ hB) (hb' ▸ hd) ht.le ht' hn

end Quartet
end Lieb
