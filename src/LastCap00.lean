import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core0 0-core0 2) = plane ((-49999/50000),(0)) := by
  rw [core0_val0,core0_val2]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core0 0-core0 2) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core0 0-core0 2) (core0 2) = (49999/100000000000) := by
  rw [u_eq,core0_val2]; norm_num [plane,cross]
private theorem base_b : cross (core0 0-core0 2) (core0 0) = (49999/100000000000) := by
  rw [u_eq,core0_val0]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (0:ℝ)*(10000000*x.re)+(-9999800:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core0 0-core0 2) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def chain := [core0 2,core0 3,core0 4,core0 0]
private theorem cond : FanConditions chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 4 at h2
    interval_cases i <;> norm_num [chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4,cross]
  · intro i h1 h2
    change i+1 < 4 at h2
    have ub : i < 3 := by omega
    interval_cases i <;> norm_num [chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4,cross]
private theorem area_val : shoelace chain = (2470453250327/50000000000000) := by
  norm_num [shoelace,chain,core0_val0, core0_val1, core0_val2, core0_val3, core0_val4,Finset.sum_range_succ,cross]
private theorem in_half : ∀ p ∈ chain, cross (core0 0-core0 2) p ≤ (49999/100000000000) := by
  intro p hp; simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rw [u_eq] <;> norm_num [core0_val0, core0_val1, core0_val2, core0_val3, core0_val4,plane,cross]

theorem cap_0 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect0 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (0:ℝ)*(10000000*x.re)+(-9999800:ℝ)*(10000000*x.im) ≤ (11876888428559095760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ chain at hp
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> apply sub <;> exact core0_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume chain cond (convex_convexHull ℝ {x | x ∈ chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [area_val] at flo
  have memA : core0 2 ∈ K := subset_convexHull ℝ _ (by simp [chain])
  have memB : core0 0 ∈ K := subset_convexHull ℝ _ (by simp [chain])
  have g := CapGeometry.straight_cap dir base_a base_b (CapGeometry.support_of_vertices _ _ in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((2470453250327/50000000000000):ℝ)) flo budget_pos upper
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_0
end FifthStrict.LastCaps
