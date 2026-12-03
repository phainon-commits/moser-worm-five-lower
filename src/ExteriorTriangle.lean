import MoserWorm.Common.Area

open MeasureTheory Set
namespace FifthGeometry

/-- A triangle on the exterior side of a supporting line contributes its
    complete area in addition to the old convex set. The line is null. -/
theorem exterior_triangle_adds_area (K H : Set MoserWorm.Plane)
    (u a b v : MoserWorm.Plane) (c : ℝ) (hu : u ≠ 0)
    (hK : ∀ z ∈ K, MoserWorm.cross u z ≤ c)
    (hT : ∀ z ∈ convexHull ℝ ({a, b, v} : Set MoserWorm.Plane),
      c ≤ MoserWorm.cross u z)
    (hKH : K ⊆ H)
    (hTH : convexHull ℝ ({a, b, v} : Set MoserWorm.Plane) ⊆ H) :
    volume K + ENNReal.ofReal (|MoserWorm.cross (b - a) (v - a)| / 2) ≤ volume H := by
  let T := convexHull ℝ ({a, b, v} : Set MoserWorm.Plane)
  have hfinite : ({a, b, v} : Set MoserWorm.Plane).Finite := by simp
  have hmeas : MeasurableSet T := (hfinite.isCompact_convexHull ℝ).isClosed.measurableSet
  have hnull : volume (K ∩ T) = 0 := by
    apply measure_mono_null (t := {z : MoserWorm.Plane | MoserWorm.cross u z = c})
    · intro z hz
      exact le_antisymm (hK z hz.1) (hT z hz.2)
    · exact MoserWorm.volume_setOf_cross_eq u hu c
  have hdisj : AEDisjoint volume K T := hnull
  have hmono : volume (K ∪ T) ≤ volume H := measure_mono (union_subset hKH hTH)
  rw [measure_union₀ hmeas.nullMeasurableSet hdisj, MoserWorm.volume_triangle] at hmono
  exact hmono

/-- Vertex-side and convexity conditions construct the hypotheses of the
    exterior-triangle measure argument. -/
theorem exterior_triangle_from_vertices (K H : Set MoserWorm.Plane)
    (u a b v : MoserWorm.Plane) (c : ℝ) (hu : u ≠ 0)
    (hK : ∀ z ∈ K, MoserWorm.cross u z ≤ c)
    (ha : c ≤ MoserWorm.cross u a) (hb : c ≤ MoserWorm.cross u b)
    (hv : c ≤ MoserWorm.cross u v)
    (hKH : K ⊆ H) (hH : Convex ℝ H)
    (haK : a ∈ K) (hbK : b ∈ K) (hvH : v ∈ H) :
    volume K + ENNReal.ofReal (|MoserWorm.cross (b - a) (v - a)| / 2) ≤ volume H := by
  have hhalf : Convex ℝ {z : MoserWorm.Plane | c ≤ MoserWorm.cross u z} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have heq : MoserWorm.cross u (s • x + t • y) =
        s * MoserWorm.cross u x + t * MoserWorm.cross u y := by
      simp only [MoserWorm.cross_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [heq]
    calc
      c = s * c + t * c := by rw [← add_mul, hst, one_mul]
      _ ≤ s * MoserWorm.cross u x + t * MoserWorm.cross u y :=
        add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have hT : ∀ z ∈ convexHull ℝ ({a, b, v} : Set MoserWorm.Plane),
      c ≤ MoserWorm.cross u z := by
    intro z hz
    apply (convexHull_min ?_ hhalf) hz
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hTH : convexHull ℝ ({a, b, v} : Set MoserWorm.Plane) ⊆ H := by
    apply convexHull_min ?_ hH
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hKH haK
    · exact hKH hbK
    · exact hvH
  exact exterior_triangle_adds_area K H u a b v c hu hK hT hKH hTH

/-- The line-cut point of a segment lies on the target support line. -/
theorem cross_cutpoint (u a v : MoserWorm.Plane) (h₀ hₒ s : ℝ)
    (ha : MoserWorm.cross u a = h₀) (hv : MoserWorm.cross u v = s)
    (hden : 0 < s - h₀) :
    MoserWorm.cross u ((1 - (s - hₒ) / (s - h₀)) • v +
      ((s - hₒ) / (s - h₀)) • a) = hₒ := by
  have heq : MoserWorm.cross u ((1 - (s - hₒ) / (s - h₀)) • v +
      ((s - hₒ) / (s - h₀)) • a) =
      (1 - (s - hₒ) / (s - h₀)) * MoserWorm.cross u v +
      ((s - hₒ) / (s - h₀)) * MoserWorm.cross u a := by
    simp only [MoserWorm.cross_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [heq, ha, hv]
  have hn : s - h₀ ≠ 0 := ne_of_gt hden
  field_simp
  ring

/-- The outer cut triangle is a homothetic copy of the original triangle. -/
theorem cut_triangle_cross (a b v : MoserWorm.Plane) (t : ℝ) :
    MoserWorm.cross (((1 - t) • v + t • b) - ((1 - t) • v + t • a))
        (v - ((1 - t) • v + t • a)) =
      t ^ 2 * MoserWorm.cross (b - a) (v - a) := by
  simp only [MoserWorm.cross_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- Under the support-coordinate hypotheses the outer cut determinant is
    exactly the square-height expression. -/
theorem cut_triangle_area_formula (a b v : MoserWorm.Plane) (h₀ hₒ s : ℝ)
    (ha : MoserWorm.cross (b - a) a = h₀)
    (hv : MoserWorm.cross (b - a) v = s)
    (hden : 0 < s - h₀) :
    MoserWorm.cross (((1 - (s - hₒ) / (s - h₀)) • v + ((s - hₒ) / (s - h₀)) • b) -
      ((1 - (s - hₒ) / (s - h₀)) • v + ((s - hₒ) / (s - h₀)) • a))
      (v - ((1 - (s - hₒ) / (s - h₀)) • v + ((s - hₒ) / (s - h₀)) • a)) =
      (s - hₒ) ^ 2 / (s - h₀) := by
  rw [cut_triangle_cross]
  have hc : MoserWorm.cross (b - a) (v - a) = s - h₀ := by
    simp only [MoserWorm.cross_apply, Complex.sub_re, Complex.sub_im] at ha hv ⊢
    linarith
  rw [hc]
  have hn : s - h₀ ≠ 0 := ne_of_gt hden
  field_simp

/-- The actual portion of the triangle outside a supporting line adds the
    square-height cap to the old set's area. -/
theorem outer_support_triangle_cap (K H : Set MoserWorm.Plane)
    (a b v : MoserWorm.Plane) (h₀ hₒ s : ℝ)
    (hu : b - a ≠ 0)
    (ha : MoserWorm.cross (b - a) a = h₀)
    (hb : MoserWorm.cross (b - a) b = h₀)
    (hv : MoserWorm.cross (b - a) v = s)
    (hK : ∀ z ∈ K, MoserWorm.cross (b - a) z ≤ hₒ)
    (hKH : K ⊆ H) (hH : Convex ℝ H)
    (haK : a ∈ K) (hbK : b ∈ K) (hvH : v ∈ H)
    (houtside : hₒ < s) :
    volume K + ENNReal.ofReal ((s - hₒ) ^ 2 / (2 * (s - h₀))) ≤ volume H := by
  have hh : h₀ ≤ hₒ := by rw [← ha]; exact hK a haK
  have hden : 0 < s - h₀ := by linarith
  let t : ℝ := (s - hₒ) / (s - h₀)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
  have ht1 : t ≤ 1 := (div_le_one₀ hden).2 (by linarith)
  let a' : MoserWorm.Plane := (1 - t) • v + t • a
  let b' : MoserWorm.Plane := (1 - t) • v + t • b
  have haH : a' ∈ H := hH hvH (hKH haK) (sub_nonneg.mpr ht1) ht0 (by ring)
  have hbH : b' ∈ H := hH hvH (hKH hbK) (sub_nonneg.mpr ht1) ht0 (by ring)
  have ha' : MoserWorm.cross (b-a) a' = hₒ := by
    exact cross_cutpoint (b-a) a v h₀ hₒ s ha hv hden
  have hb' : MoserWorm.cross (b-a) b' = hₒ := by
    exact cross_cutpoint (b-a) b v h₀ hₒ s hb hv hden
  have hhalf : Convex ℝ {z : MoserWorm.Plane | hₒ ≤ MoserWorm.cross (b-a) z} := by
    intro x hx y hy q r hq hr hqr
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have heq : MoserWorm.cross (b-a) (q • x + r • y) =
        q * MoserWorm.cross (b-a) x + r * MoserWorm.cross (b-a) y := by
      simp only [MoserWorm.cross_apply, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [heq]
    calc
      hₒ = q * hₒ + r * hₒ := by rw [← add_mul, hqr, one_mul]
      _ ≤ q * MoserWorm.cross (b-a) x + r * MoserWorm.cross (b-a) y :=
        add_le_add (mul_le_mul_of_nonneg_left hx hq) (mul_le_mul_of_nonneg_left hy hr)
  have hT : ∀ z ∈ convexHull ℝ ({a', b', v} : Set MoserWorm.Plane),
      hₒ ≤ MoserWorm.cross (b-a) z := by
    intro z hz
    apply (convexHull_min ?_ hhalf) hz
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact le_of_eq ha'.symm
    · exact le_of_eq hb'.symm
    · simpa only [Set.mem_ofPred_eq, hv] using (le_of_lt houtside)
  have hTH : convexHull ℝ ({a', b', v} : Set MoserWorm.Plane) ⊆ H := by
    apply convexHull_min ?_ hH
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hvol := exterior_triangle_adds_area K H (b-a) a' b' v hₒ hu hK hT hKH hTH
  have hcross : MoserWorm.cross (b' - a') (v - a') = (s - hₒ)^2 / (s - h₀) := by
    exact cut_triangle_area_formula a b v h₀ hₒ s ha hv hden
  have hnonneg : 0 ≤ (s - hₒ)^2 / (s - h₀) := div_nonneg (sq_nonneg _) (le_of_lt hden)
  rw [hcross, abs_of_nonneg hnonneg] at hvol
  have heq : (s - hₒ)^2 / (s - h₀) / 2 = (s - hₒ)^2 / (2 * (s - h₀)) := by
    have hn : s - h₀ ≠ 0 := ne_of_gt hden
    field_simp
  rw [heq] at hvol
  exact hvol

#print axioms outer_support_triangle_cap
#print axioms cut_triangle_cross
#print axioms cut_triangle_area_formula
#print axioms cross_cutpoint
#print axioms exterior_triangle_from_vertices
#print axioms exterior_triangle_adds_area
end FifthGeometry

