import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core1 2-core1 3) = plane ((-3275067/10000000),(-75439/200000)) := by
  rw [core1_val2,core1_val3]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core1 2-core1 3) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core1 2-core1 3) (core1 3) = (18859304209903/100000000000000) := by
  rw [u_eq,core1_val3]; norm_num [plane,cross]
private theorem base_b : cross (core1 2-core1 3) (core1 2) = (18859304209903/100000000000000) := by
  rw [u_eq,core1_val2]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (3771950:ℝ)*(10000000*x.re)+(-3275067:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core1 2-core1 3) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private theorem rect_vals : ∀ i a b, qcross ((-3275067/10000000),(-75439/200000)) (cornerQ (rect1 i) a b) ≤ (136794316668895048614847/720575940379279360000000) := by decide +kernel
theorem cap_9 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect1 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget)
    (fourLower : ((8624758145247907/36028797018963968):ℝ) ≤ (volume (convexHull ℝ (range vtx))).toReal) (x : ℂ) (hx : x ∈ H) :
    (3771950:ℝ)*(10000000*x.re)+(-3275067:ℝ)*(10000000*x.im) ≤ (11891548553062437483969736734695140835525962710321243176304500873188515799479035281710730150589/625000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have co (i : Fin 13) (a b : Bool) :
      cross (core1 2-core1 3) (plane (cornerQ (rect1 i) a b)) ≤ (136794316668895048614847/720575940379279360000000) := by
    rw [u_eq,cross_plane]
    rw [show ((136794316668895048614847/720575940379279360000000) : ℝ) = (((136794316668895048614847/720575940379279360000000) : ℚ) : ℝ) by norm_num]
    exact_mod_cast rect_vals i a b
  have sup := CapGeometry.rect_support (rect1) vtx enclose _ _ co
  have g := CapGeometry.curved_cap dir base_a base_b sup sub conv
    (core1_inside vtx enclose 3) (core1_inside vtx enclose 2) hx budget_pos fourLower upper
    (by norm_num : 0 ≤ ((318363456842858502171/429496729600000000000000):ℝ)) (by norm_num [budget,U4,U4Q])
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_9
end FifthStrict.LastCaps
