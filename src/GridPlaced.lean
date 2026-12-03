import GridMembership
import GridGeometry
import GridCharts
namespace FifthGridPlaced
open FifthStrict FifthGridMembership FifthGridWitness FifthGridMap
noncomputable def point (i : Nat) : ℂ :=
 let p := grid.getD i (0,0)
 toPlane (center.1 + (p.1:ℚ)/10000000, center.2 + (p.2:ℚ)/10000000)
theorem point_mem (i : Fin 10) : point i ∈ convexHull ℝ {z | z ∈ wormVertices} := by
 fin_cases i
 all_goals simp only [point,grid,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Int.cast_ofNat,Int.cast_neg] <;> first | exact member_0 | exact member_1 | exact member_2 | exact member_3 | exact member_4 | exact member_5 | exact member_6 | exact member_7 | exact member_8 | exact member_9
theorem placed (g : ℂ →ᵃ[ℝ] ℂ) (other : Set ℂ) (i : Fin 10) :
 g (point i) ∈ convexHull ℝ (other ∪ g '' {z | z ∈ wormVertices}) :=
 FifthGridGeometry.placed_mem g other _ (point_mem i)
end FifthGridPlaced
