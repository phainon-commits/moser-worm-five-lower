import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core0 1-core0 2) = plane ((-3263291/10000000),(-75439/200000)) := by
  rw [core0_val1,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core0 1-core0 2) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core0 1-core0 2) (core0 2) = (3771858210151/20000000000000) := by
  rw [u_eq,core0_val2]; norm_num [plane,cross]
private theorem base_b : cross (core0 1-core0 2) (core0 1) = (3771858210151/20000000000000) := by
  rw [u_eq,core0_val1]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (3771950:ℝ)*(10000000*x.re)+(-3263291:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 1-core0 2) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((-3263291/10000000),(-75439/200000)) (cornerQ (rect0 i) a b) ≤ (136792635247740707707781/720575940379279360000000) := by decide +kernel
theorem cap_3 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect0 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((8622705226953991/36028797018963968):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (3771950:ℝ)*(10000000*x.re)+(-3263291:ℝ)*(10000000*x.im) ≤ (11905363973509113752568253478286061276946129463553722271763485248188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core0 1-core0 2) (plane (cornerQ (rect0 i) a b)) ≤ (136792635247740707707781/720575940379279360000000) := by
    rw [u_eq,cross_plane]
    rw [show ((136792635247740707707781/720575940379279360000000) : ℝ) = (((136792635247740707707781/720575940379279360000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect0) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core0_inside vtx enclose 2) (core0_inside vtx enclose 1) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((461300173587284898309/429496729600000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_3
end FifthStrict.LastCaps
