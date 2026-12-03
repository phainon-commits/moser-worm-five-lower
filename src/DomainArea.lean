/-
Copyright (c) 2026 Ethan Keller. All rights reserved.
Released under Apache 2.0 license as described in the upstream LICENSE.
Copied from MoserWorm/LowerBound/Domain.lean. Proofs unchanged.
-/
import MoserWorm.Common.Area

open Set MeasureTheory Complex
open scoped ENNReal

noncomputable section
namespace MoserWorm.GlobalStrict.Four.DomainArea

private theorem cross_convex_combination (u p x y : ℂ) (a b : ℝ) (hab : a + b = 1) :
    cross u (a • x + b • y - p) =
      a * cross u (x - p) + b * cross u (y - p) := by
  simp only [cross_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination (u.re * p.im - u.im * p.re) * hab

private theorem convex_cross_nonneg (u p : ℂ) :
    Convex ℝ {z : ℂ | 0 ≤ cross u (z - p)} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ cross u (a • x + b • y - p)
  rw [cross_convex_combination _ _ _ _ _ _ hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem convex_cross_nonpos (u p : ℂ) :
    Convex ℝ {z : ℂ | cross u (z - p) ≤ 0} := by
  intro x hx y hy a b ha hb hab
  change cross u (a • x + b • y - p) ≤ 0
  rw [cross_convex_combination _ _ _ _ _ _ hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
    (mul_nonpos_of_nonneg_of_nonpos hb hy)

private theorem triangle_subset {K : Set ℂ} (hK : Convex ℝ K)
    {a b c : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    convexHull ℝ ({a, b, c} : Set ℂ) ⊆ K := by
  apply convexHull_min _ hK
  intro z hz
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

private theorem triangle_compact (a b c : ℂ) :
    IsCompact (convexHull ℝ ({a, b, c} : Set ℂ)) :=
  (((finite_singleton c).insert b).insert a).isCompact_convexHull ℝ

/-- Two triangles on opposite sides of a common chord have additive area. -/
theorem opposite_triangles_area_le {K : Set ℂ} (hK : Convex ℝ K)
    {a b c d : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (hab : b - a ≠ 0)
    (hpos : 0 ≤ cross (b - a) (c - a)) (hneg : cross (b - a) (d - a) ≤ 0) :
    ENNReal.ofReal ((cross (b - a) (c - a) - cross (b - a) (d - a)) / 2)
      ≤ volume K := by
  let S := convexHull ℝ ({a, b, c} : Set ℂ)
  let T := convexHull ℝ ({a, b, d} : Set ℂ)
  have hS : S ⊆ {z : ℂ | 0 ≤ cross (b - a) (z - a)} := by
    apply triangle_subset (convex_cross_nonneg _ _)
    · simp [cross]
    · change 0 ≤ cross (b - a) (b - a)
      rw [cross_self]
    · exact hpos
  have hT : T ⊆ {z : ℂ | cross (b - a) (z - a) ≤ 0} := by
    apply triangle_subset (convex_cross_nonpos _ _)
    · simp [cross]
    · change cross (b - a) (b - a) ≤ 0
      rw [cross_self]
    · exact hneg
  have hinter : S ∩ T ⊆ {z : ℂ | cross (b - a) (z - a) = 0} := by
    intro z hz
    exact le_antisymm (hT hz.2) (hS hz.1)
  have hnull : volume (S ∩ T) = 0 :=
    measure_mono_null hinter (volume_cross_line (b - a) a hab)
  have harea : volume (S ∪ T) = volume S + volume T :=
    measure_union₀ (triangle_compact a b d).measurableSet.nullMeasurableSet hnull
  have hsub : S ∪ T ⊆ K :=
    union_subset (triangle_subset hK ha hb hc) (triangle_subset hK ha hb hd)
  have h : volume (S ∪ T) ≤ volume K := measure_mono hsub
  rw [harea, show volume S = _ from volume_triangle a b c,
    show volume T = _ from volume_triangle a b d,
    abs_of_nonneg hpos, abs_of_nonpos hneg,
    ← ENNReal.ofReal_add (div_nonneg hpos (by norm_num))
      (div_nonneg (neg_nonneg.2 hneg) (by norm_num))] at h
  convert h using 1
  congr 1
  ring

/-- Chord/extent bound in determinant form. No position relative to the chord
is assumed for the two points measuring the perpendicular extent. -/
theorem chord_cross_bound {K : Set ℂ} (hK : Convex ℝ K)
    {a b c d : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    ENNReal.ofReal (|cross (b - a) (c - d)| / 2) ≤ volume K := by
  by_cases hab : b - a = 0
  · simp [hab, cross]
  have he : cross (b - a) (c - d) =
      cross (b - a) (c - a) - cross (b - a) (d - a) := by
    simp only [cross_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [he]
  by_cases hpos : 0 ≤ cross (b - a) (c - a)
  · by_cases hneg : cross (b - a) (d - a) ≤ 0
    · rw [abs_of_nonneg (sub_nonneg.2 (hneg.trans hpos))]
      exact opposite_triangles_area_le hK ha hb hc hd hab hpos hneg
    · have hdp : 0 ≤ cross (b - a) (d - a) := (lt_of_not_ge hneg).le
      by_cases hcd : cross (b - a) (d - a) ≤ cross (b - a) (c - a)
      · refine (ENNReal.ofReal_le_ofReal ?_).trans (triangle_area_le_volume hK ha hb hc)
        rw [abs_of_nonneg (sub_nonneg.2 hcd), abs_of_nonneg hpos]
        linarith
      · refine (ENNReal.ofReal_le_ofReal ?_).trans (triangle_area_le_volume hK ha hb hd)
        rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_ge hcd)), abs_of_nonneg hdp]
        linarith
  · have hcn : cross (b - a) (c - a) ≤ 0 := (lt_of_not_ge hpos).le
    by_cases hdp : 0 ≤ cross (b - a) (d - a)
    · rw [abs_of_nonpos (sub_nonpos.2 (hcn.trans hdp))]
      convert opposite_triangles_area_le hK ha hb hd hc hab hdp hcn using 1
      congr 1
      ring
    · have hdn : cross (b - a) (d - a) ≤ 0 := (lt_of_not_ge hdp).le
      by_cases hcd : cross (b - a) (d - a) ≤ cross (b - a) (c - a)
      · refine (ENNReal.ofReal_le_ofReal ?_).trans (triangle_area_le_volume hK ha hb hd)
        rw [abs_of_nonneg (sub_nonneg.2 hcd), abs_of_nonpos hdn]
        linarith
      · refine (ENNReal.ofReal_le_ofReal ?_).trans (triangle_area_le_volume hK ha hb hc)
        rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_ge hcd)), abs_of_nonpos hcn]
        linarith

theorem triangle_shoelace_eq (a b c : ℂ) :
    shoelace [a, b, c] = cross (b - a) (c - a) / 2 := by
  norm_num [shoelace, Finset.sum_range_succ, cross]
  ring

theorem quadrilateral_shoelace_eq (a b c d : ℂ) :
    shoelace [a, b, c, d] = cross (c - a) (d - b) / 2 := by
  norm_num [shoelace, Finset.sum_range_succ, cross]
  ring

/-- Three-point signed shoelace bounds require no fan-validity test. -/
theorem triangle_shoelace_le_volume {K : Set ℂ} (hK : Convex ℝ K)
    {a b c : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    ENNReal.ofReal (shoelace [a, b, c]) ≤ volume K := by
  rw [triangle_shoelace_eq]
  exact (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))).trans
    (triangle_area_le_volume hK ha hb hc)

/-- Any ordered four points in a convex set give a signed shoelace lower
bound, even for a crossed or degenerate quadrilateral. -/
theorem quadrilateral_shoelace_le_volume {K : Set ℂ} (hK : Convex ℝ K)
    {a b c d : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    ENNReal.ofReal (shoelace [a, b, c, d]) ≤ volume K := by
  rw [quadrilateral_shoelace_eq]
  exact (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))).trans
    (chord_cross_bound hK ha hc hd hb)

end MoserWorm.GlobalStrict.Four.DomainArea
