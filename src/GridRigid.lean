import GridSupport
import CircleChart
namespace FifthGridRigid
open FifthStrict
 theorem in_convex_container (g : ℂ ≃ᵢ ℂ) (H : Set ℂ) (hc : Convex ℝ H)
 (hv : ∀ z ∈ wormVertices, g z ∈ H) (i : Fin 10) : g (FifthGridPlaced.point i) ∈ H := by
  let a : ℂ →ᵃ[ℝ] ℂ := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hs : g (FifthGridPlaced.point i) ∈ convexHull ℝ (g '' {z | z ∈ wormVertices}) := by
    have hh : a (FifthGridPlaced.point i) ∈ a '' convexHull ℝ {z | z ∈ wormVertices} := ⟨_,FifthGridPlaced.point_mem i,rfl⟩
    rw [a.image_convexHull] at hh
    exact hh
  apply convexHull_min _ hc hs
  rintro z ⟨x,hx,rfl⟩
  exact hv x hx
end FifthGridRigid
