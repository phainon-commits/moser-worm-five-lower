import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core0 2-core0 3) = plane ((4902413/10000000),(-931939/10000000)) := by
  rw [core0_val2,core0_val3]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core0 2-core0 3) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core0 2-core0 3) (core0 3) = (4659553063621/100000000000000) := by
  rw [u_eq,core0_val3]; norm_num [plane,cross]
private theorem base_b : cross (core0 2-core0 3) (core0 2) = (4659553063621/100000000000000) := by
  rw [u_eq,core0_val2]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (931939:ℝ)*(10000000*x.re)+(4902413:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 2-core0 3) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((4902413/10000000),(-931939/10000000)) (cornerQ (rect0 i) a b) ≤ (34499207628906753157079/720575940379279360000000) := by decide +kernel
theorem cap_4 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect0 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((8622705226953991/36028797018963968):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (931939:ℝ)*(10000000*x.re)+(4902413:ℝ)*(10000000*x.im) ≤ (3033294170068601374765673392035944157384365051925475964390438373188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core0 2-core0 3) (plane (cornerQ (rect0 i) a b)) ≤ (34499207628906753157079/720575940379279360000000) := by
    rw [u_eq,cross_plane]
    rw [show ((34499207628906753157079/720575940379279360000000) : ℝ) = (((34499207628906753157079/720575940379279360000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect0) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core0_inside vtx enclose 3) (core0_inside vtx enclose 2) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((233884801801107447189/214748364800000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_4
end FifthStrict.LastCaps
