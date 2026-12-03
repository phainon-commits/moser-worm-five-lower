import GridTriangle
namespace FifthGridMembership
open FifthStrict FifthGridGeometry FifthGridWitness
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem member_0 : toPlane (center.1 + (-1506509:ℚ)/10000000, center.2 + (-2531385:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_0
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 1) (qp 6) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_1 : toPlane (center.1 + (-1163425:ℚ)/10000000, center.2 + (-2527714:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_1
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 1) (qp 2) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_2 : toPlane (center.1 + (89255:ℚ)/10000000, center.2 + (-2374877:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_2
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 2) (qp 3) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_3 : toPlane (center.1 + (2323265:ℚ)/10000000, center.2 + (-1619156:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_3
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 4) (qp 5) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_4 : toPlane (center.1 + (2467707:ℚ)/10000000, center.2 + (447488:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_4
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 5) (qp 6) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_5 : toPlane (center.1 + (342930:ℚ)/10000000, center.2 + (1514090:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_5
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 2) (qp 6) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_6 : toPlane (center.1 + (110447:ℚ)/10000000, center.2 + (1594894:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_6
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 2) (qp 7) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_7 : toPlane (center.1 + (-585550:ℚ)/10000000, center.2 + (1777424:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_7
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 3) (qp 9) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_8 : toPlane (center.1 + (-880095:ℚ)/10000000, center.2 + (1836895:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_8
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 3) (qp 10) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
theorem member_9 : toPlane (center.1 + (-1198025:ℚ)/10000000, center.2 + (1882341:ℚ)/10000000) ∈ convexHull ℝ {z | z ∈ wormVertices} := by
  have h := witness_9
  rcases h with ⟨ha,hb,hc,hs,hx,hy⟩
  apply rational_triangle (qp 0) (qp 3) (qp 11) _ _ _ _ ha hb hc hs hx hy
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
  · simp [wormVertices,qp,pointsQ]
end FifthGridMembership
