import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core0 0-core0 1) = plane ((-6736509/10000000),(75439/200000)) := by
  rw [core0_val0,core0_val1]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core0 0-core0 1) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core0 0-core0 1) (core0 1) = (3771900911649/20000000000000) := by
  rw [u_eq,core0_val1]; norm_num [plane,cross]
private theorem base_b : cross (core0 0-core0 1) (core0 0) = (3771900911649/20000000000000) := by
  rw [u_eq,core0_val0]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (-3771950:ℝ)*(10000000*x.re)+(-6736509:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 1) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((-6736509/10000000),(75439/200000)) (cornerQ (rect0 i) a b) ≤ (137288918511663337633019/720575940379279360000000) := by decide +kernel
theorem cap_2 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect0 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((8622705226953991/36028797018963968):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (-3771950:ℝ)*(10000000*x.re)+(-6736509:ℝ)*(10000000*x.im) ≤ (11956334500135534383190509290111799469001853093445594677769344623188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core0 0-core0 1) (plane (cornerQ (rect0 i) a b)) ≤ (137288918511663337633019/720575940379279360000000) := by
    rw [u_eq,cross_plane]
    rw [show ((137288918511663337633019/720575940379279360000000) : ℝ) = (((137288918511663337633019/720575940379279360000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect0) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core0_inside vtx enclose 1) (core0_inside vtx enclose 0) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((570218004250885307557/429496729600000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_2
end FifthStrict.LastCaps
