import ExteriorTriangle
import MoserWorm.LowerBound.Fan
import LastKernels
open MeasureTheory Set Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.CapGeometry

/-- The signed height of an exterior point is paid for by the area above a
supporting chord, even when the retained polygon has more than three vertices. -/
theorem straight_cap {K H : Set ℂ} {a b v : ℂ} {h0 B U : ℝ}
    (dir : b-a ≠ 0) (ba : cross (b-a) a = h0) (bb : cross (b-a) b = h0)
    (support : ∀ x ∈ K, cross (b-a) x ≤ h0)
    (sub : K ⊆ H) (conv : Convex ℝ H) (ha : a ∈ K) (hb : b ∈ K) (hv : v ∈ H)
    (nonneg : 0 ≤ B) (lower : ENNReal.ofReal B ≤ volume K)
    (nonnegU : 0 ≤ U) (upper : volume H ≤ ENNReal.ofReal U) :
    cross (b-a) v ≤ h0+2*(U-B) := by
  have bound : B ≤ U := by
    exact (ENNReal.ofReal_le_ofReal_iff nonnegU).mp (lower.trans ((measure_mono sub).trans upper))
  by_cases h : cross (b-a) v ≤ h0
  · linarith
  have ht := FifthGeometry.exterior_triangle_from_vertices K H (b-a) a b v h0 dir support
    ba.ge bb.ge (le_of_not_ge h) sub conv ha hb hv
  have e : cross (b-a) (v-a) = cross (b-a) v-h0 := by
    rw [←ba]
    simp only [cross_apply,Complex.sub_re,Complex.sub_im]
    ring
  rw [e,abs_of_nonneg (by linarith)] at ht
  have fin : ENNReal.ofReal (B + (cross (b-a) v-h0)/2) ≤ ENNReal.ofReal U := by
    rw [ENNReal.ofReal_add nonneg (by linarith)]
    exact (add_le_add_left lower _).trans (ht.trans upper)
  have hh := (ENNReal.ofReal_le_ofReal_iff nonnegU).mp fin
  linarith

theorem support_of_vertices {l : List ℂ} (u : ℂ) (c : ℝ)
    (h : ∀ a ∈ l, cross u a ≤ c) : ∀ a ∈ convexHull ℝ {x | x ∈ l}, cross u a ≤ c :=
  convexHull_min h (convex_halfSpace_le (cross_isLinearMap_right u) c)

#print axioms straight_cap
end FifthStrict.CapGeometry
