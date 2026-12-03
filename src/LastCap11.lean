import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core1 4-core1 5) = plane ((3612799/10000000),(110459/2000000)) := by
  rw [core1_val4,core1_val5]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core1 4-core1 5) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core1 4-core1 5) (core1 5) = (3319547105311/100000000000000) := by
  rw [u_eq,core1_val5]; norm_num [plane,cross]
private theorem base_b : cross (core1 4-core1 5) (core1 4) = (3319547105311/100000000000000) := by
  rw [u_eq,core1_val4]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (-552295:ℝ)*(10000000*x.re)+(3612799:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core1 4-core1 5) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((3612799/10000000),(110459/2000000)) (cornerQ (rect1 i) a b) ≤ (24818413007513989927847/720575940379279360000000) := by decide +kernel
theorem cap_11 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect1 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((8624758145247907/36028797018963968):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (-552295:ℝ)*(10000000*x.re)+(3612799:ℝ)*(10000000*x.im) ≤ (2179185184536641511775578078529599547606921940982635388218563373188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core1 4-core1 5) (plane (cornerQ (rect1 i) a b)) ≤ (24818413007513989927847/720575940379279360000000) := by
    rw [u_eq,cross_plane]
    rw [show ((24818413007513989927847/720575940379279360000000) : ℝ) = (((24818413007513989927847/720575940379279360000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect1) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core1_inside vtx enclose 5) (core1_inside vtx enclose 4) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((318336968645061843151/429496729600000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_11
end FifthStrict.LastCaps
