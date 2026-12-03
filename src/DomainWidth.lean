/-
Copyright (c) 2026 Ethan Keller. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Triangle-width proofs copied unchanged from MoserWorm/LowerBound/Domain.lean.
-/
import DomainArea
import MoserWorm.LowerBound.Placement

open MoserWorm Set MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace MoserWorm.GlobalStrict.Four.DomainWidth
private theorem triangle_width_inequality (x y n : ℝ) (hn : 0 ≤ n)
    (hnorm : n ^ 2 = x ^ 2 + y ^ 2) :
    Real.sqrt 3 * n ≤ 2 * |y| ∨
      Real.sqrt 3 * n ≤ |Real.sqrt 3 * x - y| ∨
      Real.sqrt 3 * n ≤ |Real.sqrt 3 * x + y| := by
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsn : (Real.sqrt 3 * n) ^ 2 = 3 * n ^ 2 := by rw [mul_pow, hs2]
  have hsx : (Real.sqrt 3 * |x|) ^ 2 = 3 * x ^ 2 := by rw [mul_pow, hs2, sq_abs]
  by_cases hy : Real.sqrt 3 * n ≤ 2 * |y|
  · exact Or.inl hy
  have hysq : (2 * |y|) ^ 2 ≤ (Real.sqrt 3 * n) ^ 2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hs hn)).2 (le_of_not_ge hy)
  have hxy : |y| ≤ Real.sqrt 3 * |x| := by
    apply (sq_le_sq₀ (abs_nonneg y) (by positivity)).1
    rw [hsx, sq_abs]
    nlinarith [sq_abs y]
  have hsum : Real.sqrt 3 * n ≤ Real.sqrt 3 * |x| + |y| := by
    apply (sq_le_sq₀ (mul_nonneg hs hn) (by positivity)).1
    have hp := mul_nonneg (abs_nonneg y) (sub_nonneg.2 hxy)
    nlinarith [sq_abs y]
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · right; right
      calc
        Real.sqrt 3 * n ≤ Real.sqrt 3 * |x| + |y| := hsum
        _ = Real.sqrt 3 * x + y := by rw [abs_of_nonneg hx, abs_of_nonneg hy]
        _ ≤ |Real.sqrt 3 * x + y| := le_abs_self _
    · right; left
      calc
        Real.sqrt 3 * n ≤ Real.sqrt 3 * |x| + |y| := hsum
        _ = Real.sqrt 3 * x - y := by rw [abs_of_nonneg hx, abs_of_nonpos hy]; ring
        _ ≤ |Real.sqrt 3 * x - y| := le_abs_self _
  · rcases le_total 0 y with hy | hy
    · right; left
      calc
        Real.sqrt 3 * n ≤ Real.sqrt 3 * |x| + |y| := hsum
        _ = -(Real.sqrt 3 * x - y) := by rw [abs_of_nonpos hx, abs_of_nonneg hy]; ring
        _ ≤ |Real.sqrt 3 * x - y| := neg_le_abs _
    · right; right
      calc
        Real.sqrt 3 * n ≤ Real.sqrt 3 * |x| + |y| := hsum
        _ = -(Real.sqrt 3 * x + y) := by rw [abs_of_nonpos hx, abs_of_nonpos hy]; ring
        _ ≤ |Real.sqrt 3 * x + y| := neg_le_abs _

/-- The equilateral triangle has width at least √3/4 in every direction,
stated homogeneously so no division by a possibly zero direction is needed. -/
theorem triangle_cross_width (u : ℂ) :
    ∃ v ∈ vertsT, ∃ w ∈ vertsT,
      Real.sqrt 3 * ‖u‖ / 4 ≤ |cross u (v - w)| := by
  have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
  rcases triangle_width_inequality u.re u.im ‖u‖ (norm_nonneg _) hn with h | h | h
  · refine ⟨⟨1 / 4, -(Real.sqrt 3 / 12)⟩, by simp [vertsT],
      ⟨-(1 / 4), -(Real.sqrt 3 / 12)⟩, by simp [vertsT], ?_⟩
    have he : cross u (⟨1 / 4, -(Real.sqrt 3 / 12)⟩ -
        (⟨-(1 / 4), -(Real.sqrt 3 / 12)⟩ : ℂ)) = -u.im / 2 := by
      simp only [cross_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [he, abs_div, abs_neg]
    norm_num
    linarith
  · refine ⟨⟨0, Real.sqrt 3 / 6⟩, by simp [vertsT],
      ⟨-(1 / 4), -(Real.sqrt 3 / 12)⟩, by simp [vertsT], ?_⟩
    have he : cross u (⟨0, Real.sqrt 3 / 6⟩ -
        (⟨-(1 / 4), -(Real.sqrt 3 / 12)⟩ : ℂ)) =
        (Real.sqrt 3 * u.re - u.im) / 4 := by
      simp only [cross_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [he, abs_div]
    norm_num
    linarith
  · refine ⟨⟨0, Real.sqrt 3 / 6⟩, by simp [vertsT],
      ⟨1 / 4, -(Real.sqrt 3 / 12)⟩, by simp [vertsT], ?_⟩
    have he : cross u (⟨0, Real.sqrt 3 / 6⟩ -
        (⟨1 / 4, -(Real.sqrt 3 / 12)⟩ : ℂ)) =
        (Real.sqrt 3 * u.re + u.im) / 4 := by
      simp only [cross_apply, Complex.sub_re, Complex.sub_im]; ring
    rw [he, abs_div]
    norm_num
    linarith

theorem placed_triangle_cross_width (p : Placement) (u : ℂ) :
    ∃ v ∈ placementHull p, ∃ w ∈ placementHull p,
      Real.sqrt 3 * ‖u‖ / 4 ≤ |cross u (v - w)| := by
  let r := Complex.exp (p.angle 0 * Complex.I)
  obtain ⟨v, hv, w, hw, hh⟩ := triangle_cross_width ((starRingEnd ℂ) r * u)
  refine ⟨placeVertex p 0 v, placeVertex_mem_placementHull p 0 hv,
    placeVertex p 0 w, placeVertex_mem_placementHull p 0 hw, ?_⟩
  have hnorm : ‖(starRingEnd ℂ) r * u‖ = ‖u‖ := by
    simp [r]
  have he : cross u (placeVertex p 0 v - placeVertex p 0 w) =
      cross ((starRingEnd ℂ) r * u) (v - w) := by
    simp only [placeVertex, cross_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, r]
    ring
  rw [he]
  rw [hnorm] at hh
  exact hh

end MoserWorm.GlobalStrict.Four.DomainWidth
