import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core1 0-core1 2) = plane ((-6724733/10000000),(75439/200000)) := by
  rw [core1_val0,core1_val2]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core1 0-core1 2) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core1 0-core1 2) (core1 2) = (18859531398297/100000000000000) := by
  rw [u_eq,core1_val2]; norm_num [plane,cross]
private theorem base_b : cross (core1 0-core1 2) (core1 0) = (18859531398297/100000000000000) := by
  rw [u_eq,core1_val0]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (-3771950:ℝ)*(10000000*x.re)+(-6724733:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core1 0-core1 2) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((-6724733/10000000),(75439/200000)) (cornerQ (rect1 i) a b) ≤ (8582817705048626546573/45035996273704960000000) := by decide +kernel
theorem cap_8 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect1 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((8624758145247907/36028797018963968):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (-3771950:ℝ)*(10000000*x.re)+(-6724733:ℝ)*(10000000*x.im) ≤ (11943503920689524900163641816402312524757435265869195828282039935688515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core1 0-core1 2) (plane (cornerQ (rect1 i) a b)) ≤ (8582817705048626546573/45035996273704960000000) := by
    rw [u_eq,cross_plane]
    rw [show ((8582817705048626546573/45035996273704960000000) : ℝ) = (((8582817705048626546573/45035996273704960000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect1) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core1_inside vtx enclose 2) (core1_inside vtx enclose 0) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((399709485036402409779/429496729600000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_8
end FifthStrict.LastCaps
