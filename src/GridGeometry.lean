import WormData
import Mathlib.Analysis.Convex.Hull
namespace FifthGridGeometry
open FifthStrict
/-- Any established worm-hull point remains in the five-worm hull under a real affine placement. -/
theorem placed_mem (g : ℂ →ᵃ[ℝ] ℂ) (other : Set ℂ) (x : ℂ)
 (hx : x ∈ convexHull ℝ {z | z ∈ wormVertices}) :
 g x ∈ convexHull ℝ (other ∪ g '' {z | z ∈ wormVertices}) := by
 have hh : g x ∈ g '' convexHull ℝ {z | z ∈ wormVertices} := ⟨x,hx,rfl⟩
 rw [g.image_convexHull] at hh
 exact convexHull_mono (Set.subset_union_right) hh
end FifthGridGeometry
