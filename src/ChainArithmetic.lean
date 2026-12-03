import Slab

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

def edgeArea (n : ℕ) (p : ℕ → Plane) : ℝ :=
  ∑ i ∈ Finset.range n, cross (p i) (p (i + 1)) / 2

theorem shoelace_strip_edges (p q u v : Plane) :
    shoelace [p,q,v,u] =
      cross p q / 2 - cross u v / 2 + (cross q v / 2 - cross p u / 2) := by
  rw [shoelace_quad]
  simp only [cross_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem sum_strip_edges (n : ℕ) (p u : ℕ → Plane) (h0 : p 0 = u 0) (hn : p n = u n) :
    (∑ i ∈ Finset.range n, shoelace [p i,p (i+1),u (i+1),u i]) =
      edgeArea n p - edgeArea n u := by
  simp only [shoelace_strip_edges, Finset.sum_add_distrib, Finset.sum_sub_distrib, edgeArea]
  have h := Finset.sum_range_sub' (fun i => cross (p i) (u i) / 2) n
  simp only [Finset.sum_sub_distrib, h0, hn, cross_self, zero_div, sub_self] at h
  linarith
     
/-- Inserting a point of an edge preserves the signed sum of the two edges. -/
theorem cross_insert_affine (p q : Plane) (t : ℝ) :
    cross p ((1-t) • p + t • q) + cross ((1-t) • p + t • q) q = cross p q := by
  simp only [cross_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

/-- Interpolation realizes any abscissa weakly between distinct edge abscissas. -/
theorem edge_interpolate {K : Set Plane} (hK : Convex ℝ K)
    {d p q : Plane} (hp : p ∈ K) (hq : q ∈ K) {x : ℝ}
    (hl : abscissa d p ≤ x) (hr : x ≤ abscissa d q)
    (h : abscissa d p < abscissa d q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((1-t) • p + t • q) ∈ K ∧ abscissa d ((1-t) • p + t • q) = x := by
  let t := (x - abscissa d p) / (abscissa d q - abscissa d p)
  have hd := sub_pos.mpr h
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht1 : t ≤ 1 := (div_le_one hd).2 (sub_le_sub_right hr _)
  have hg : t * (abscissa d q - abscissa d p) = x - abscissa d p :=
    div_mul_cancel₀ _ hd.ne'
  refine ⟨t,ht0,ht1,hK hp hq (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t),?_⟩
  rw [abscissa_combo]
  linarith [hg]

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.edge_interpolate

