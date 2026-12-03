import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core2 2-core2 3) = plane ((-1633649/5000000),(-94159/250000)) := by
  rw [core2_val2,core2_val3]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core2 2-core2 3) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core2 2-core2 3) (core2 3) = (9415679804403/50000000000000) := by
  rw [u_eq,core2_val3]; norm_num [plane,cross]
private theorem base_b : cross (core2 2-core2 3) (core2 2) = (9415679804403/50000000000000) := by
  rw [u_eq,core2_val2]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (3766360:ℝ)*(10000000*x.re)+(-3267298:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core2 2-core2 3) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((-1633649/5000000),(-94159/250000)) (cornerQ (rect2 i) a b) ≤ (68345796851691587328253/360287970189639680000000) := by decide +kernel
theorem cap_14 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect2 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((17250952816530673/72057594037927936):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (3766360:ℝ)*(10000000*x.re)+(-3267298:ℝ)*(10000000*x.im) ≤ (11877510972801951101583609877892408103604539018065030941807430560688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core2 2-core2 3) (plane (cornerQ (rect2 i) a b)) ≤ (68345796851691587328253/360287970189639680000000) := by
    rw [u_eq,cross_plane]
    rw [show ((68345796851691587328253/360287970189639680000000) : ℝ) = (((68345796851691587328253/360287970189639680000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect2) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core2_inside vtx enclose 3) (core2_inside vtx enclose 2) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((132506232505343179061/214748364800000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_14
end FifthStrict.LastCaps
