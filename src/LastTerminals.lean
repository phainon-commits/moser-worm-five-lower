import ActualCaps
import CapsExclusion
open Set Complex MoserWorm MoserWorm.GlobalStrict.Four FifthCapRows FifthCapsContainer
namespace FifthStrict.LastCaps

theorem exclude_with_lower_0 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 0) p)
    (hl : (8622705226953991/36028797018963968 : ℝ) ≤ placementArea p) : budget < normArea5 p w := by
  by_contra! cheap
  apply FifthCapsExclusion.no_pose_0 (normHull5 p w) w (normHull5_convex p w) (fun z hz => worm_subset5 p w ⟨z,hz,rfl⟩)
  intro c hc z hz
  simp only [ids_0, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact actualCap0 p w source cheap z hz
  · exact actualCap1 p w source cheap z hz
  · exact actualCap2 p w source cheap hl z hz
  · exact actualCap3 p w source cheap hl z hz
  · exact actualCap4 p w source cheap hl z hz
  · exact actualCap5 p w source cheap hl z hz
#print axioms exclude_with_lower_0

theorem exclude_with_lower_1 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 1) p)
    (hl : (8624758145247907/36028797018963968 : ℝ) ≤ placementArea p) : budget < normArea5 p w := by
  by_contra! cheap
  apply FifthCapsExclusion.no_pose_1 (normHull5 p w) w (normHull5_convex p w) (fun z hz => worm_subset5 p w ⟨z,hz,rfl⟩)
  intro c hc z hz
  simp only [ids_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact actualCap6 p w source cheap z hz
  · exact actualCap7 p w source cheap z hz
  · exact actualCap8 p w source cheap hl z hz
  · exact actualCap9 p w source cheap hl z hz
  · exact actualCap10 p w source cheap hl z hz
  · exact actualCap11 p w source cheap hl z hz
#print axioms exclude_with_lower_1

theorem exclude_with_lower_2 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (source : LastRect.InRaw (LastRect.sourceBoxes 2) p)
    (hl : (17250952816530673/72057594037927936 : ℝ) ≤ placementArea p) : budget < normArea5 p w := by
  by_contra! cheap
  apply FifthCapsExclusion.no_pose_2 (normHull5 p w) w (normHull5_convex p w) (fun z hz => worm_subset5 p w ⟨z,hz,rfl⟩)
  intro c hc z hz
  simp only [ids_2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact actualCap12 p w source cheap z hz
  · exact actualCap13 p w source cheap hl z hz
  · exact actualCap14 p w source cheap hl z hz
  · exact actualCap15 p w source cheap hl z hz
  · exact actualCap16 p w source cheap hl z hz
#print axioms exclude_with_lower_2
end FifthStrict.LastCaps

