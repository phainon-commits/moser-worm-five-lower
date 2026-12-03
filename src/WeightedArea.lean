import MoserWorm.Common.Area
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- A certificate can average any finitely many signed area lower bounds. -/
theorem weightedArea_le {ι : Type*} (s : Finset ι) (weight lower : ι → ℝ)
    {area : ℝ} (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hs : 0 < ∑ i ∈ s, weight i) (hl : ∀ i ∈ s, lower i ≤ area) :
    (∑ i ∈ s, weight i * lower i) / (∑ i ∈ s, weight i) ≤ area := by
  apply (div_le_iff₀ hs).2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_comm area]
    exact mul_le_mul_of_nonneg_left (hl i hi) (hw i hi)

/-- The area threshold follows strictly from a positive weighted margin. -/
theorem lt_of_weightedArea {ι : Type*} (s : Finset ι) (weight lower : ι → ℝ)
    {target area : ℝ} (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hs : 0 < ∑ i ∈ s, weight i) (hl : ∀ i ∈ s, lower i ≤ area)
    (hcert : target * (∑ i ∈ s, weight i) < ∑ i ∈ s, weight i * lower i) :
    target < area :=
  lt_of_lt_of_le ((lt_div_iff₀ hs).2 hcert) (weightedArea_le s weight lower hw hs hl)

/-- Strict weighted area soundness also covers sets of infinite area. -/
theorem ofReal_lt_of_weightedArea {ι : Type*} (s : Finset ι) (weight lower : ι → ℝ)
    {target : ℝ} (ht : 0 ≤ target) {area : ℝ≥0∞}
    (hw : ∀ i ∈ s, 0 ≤ weight i) (hs : 0 < ∑ i ∈ s, weight i)
    (hl : ∀ i ∈ s, ENNReal.ofReal (lower i) ≤ area)
    (hcert : target * (∑ i ∈ s, weight i) < ∑ i ∈ s, weight i * lower i) :
    ENNReal.ofReal target < area := by
  by_cases ha : area = ∞
  · rw [ha]
    exact ENNReal.ofReal_lt_top
  have hb (i) (hi : i ∈ s) : lower i ≤ area.toReal := by
    by_cases hh : 0 ≤ lower i
    · have h := ENNReal.toReal_mono ha (hl i hi)
      rwa [ENNReal.toReal_ofReal hh] at h
    · exact (le_of_not_ge hh).trans ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal ha]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2
    (lt_of_weightedArea s weight lower hw hs hb hcert)

/-- Projection coordinates are realized by multiplication by the conjugate direction. -/
def projected (d p : Plane) : Plane := (starRingEnd Plane) d * p

theorem projected_re (d p : Plane) :
    (projected d p).re = d.re * p.re + d.im * p.im := by
  simp [projected, Complex.mul_re]

theorem projected_im (d p : Plane) :
    (projected d p).im = d.re * p.im - d.im * p.re := by
  simp [projected, Complex.mul_im]
  ring

/-- The directional coordinates multiply each signed shoelace edge by the same factor. -/
theorem cross_projected (d p q : Plane) :
    cross (projected d p) (projected d q) = Complex.normSq d * cross p q := by
  rw [cross_apply, projected_re, projected_im, projected_re, projected_im,
    Complex.normSq_apply, cross_apply]
  ring

/-- A signed full edge contribution with the endpoint telescoping terms removed. -/
def trapezoid (p q : Plane) : ℝ :=
  (q.re - p.re) * (p.im + q.im) / 2

theorem cross_eq_trapezoid (p q : Plane) :
    cross p q / 2 = (q.re * q.im - p.re * p.im) / 2 - trapezoid p q := by
  unfold cross trapezoid
  ring

/-- The two linear interpolants are joined at common abscissas on a strip. -/
theorem trapezoid_sub {p q u v : Plane} (hp : p.re = u.re) (hq : q.re = v.re) :
    trapezoid u v - trapezoid p q =
      (q.re - p.re) * ((u.im - p.im) + (v.im - q.im)) / 2 := by
  unfold trapezoid
  rw [← hp, ← hq]
  ring

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.lt_of_weightedArea
#print axioms MoserWorm.GlobalStrict.Four.cross_projected
#print axioms MoserWorm.GlobalStrict.Four.trapezoid_sub



#print axioms MoserWorm.GlobalStrict.Four.ofReal_lt_of_weightedArea

