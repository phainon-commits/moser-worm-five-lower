import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core2 3-core2 4) = plane ((2460589/5000000),(-58329/625000)) := by
  rw [core2_val3,core2_val4]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core2 3-core2 4) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core2 3-core2 4) (core2 4) = (2333085380141/50000000000000) := by
  rw [u_eq,core2_val4]; norm_num [plane,cross]
private theorem base_b : cross (core2 3-core2 4) (core2 3) = (2333085380141/50000000000000) := by
  rw [u_eq,core2_val3]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (933264:ℝ)*(10000000*x.re)+(4921178:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core2 3-core2 4) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((2460589/5000000),(-58329/625000)) (cornerQ (rect2 i) a b) ≤ (17406897141364794576979/360287970189639680000000) := by decide +kernel
theorem cap_15 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect2 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((17250952816530673/72057594037927936):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (933264:ℝ)*(10000000*x.re)+(4921178:ℝ)*(10000000*x.im) ≤ (3042784223530691527708532977563501599603769089967306027256649310688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core2 3-core2 4) (plane (cornerQ (rect2 i) a b)) ≤ (17406897141364794576979/360287970189639680000000) := by
    rw [u_eq,cross_plane]
    rw [show ((17406897141364794576979/360287970189639680000000) : ℝ) = (((17406897141364794576979/360287970189639680000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect2) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core2_inside vtx enclose 4) (core2_inside vtx enclose 3) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((14462675062455823111/21474836480000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_15
end FifthStrict.LastCaps
