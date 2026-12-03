import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core2 0-core2 3) = plane ((-49999/50000),(0)) := by
  rw [core2_val0,core2_val3]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core2 0-core2 3) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core2 0-core2 3) (core2 3) = (349993/500000000000) := by
  rw [u_eq,core2_val3]; norm_num [plane,cross]
private theorem base_b : cross (core2 0-core2 3) (core2 0) = (349993/500000000000) := by
  rw [u_eq,core2_val0]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (0:ℝ)*(10000000*x.re)+(-9999800:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core2 0-core2 3) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def chain := [core2 3,core2 4,core2 5,core2 6,core2 0]
private theorem cond : FanConditions chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [chain,core2_val0, core2_val1, core2_val2, core2_val3, core2_val4, core2_val5, core2_val6,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [chain,core2_val0, core2_val1, core2_val2, core2_val3, core2_val4, core2_val5, core2_val6,cross]
private theorem area_val : shoelace chain = (9897849357733/200000000000000) := by
  norm_num [shoelace,chain,core2_val0, core2_val1, core2_val2, core2_val3, core2_val4, core2_val5, core2_val6,Finset.sum_range_succ,cross]
private theorem in_half : ∀ p ∈ chain, cross (core2 0-core2 3) p ≤ (349993/500000000000) := by
  intro p hp; simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [u_eq] <;> norm_num [core2_val0, core2_val1, core2_val2, core2_val3, core2_val4, core2_val5, core2_val6,plane,cross]

theorem cap_12 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect2 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (0:ℝ)*(10000000*x.re)+(-9999800:ℝ)*(10000000*x.im) ≤ (11871883317051283260058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ chain at hp
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core2_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume chain cond (convex_convexHull ℝ {x | x ∈ chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [area_val] at flo
  have memA : core2 3 ∈ K := subset_convexHull ℝ _ (by simp [chain])
  have memB : core2 0 ∈ K := subset_convexHull ℝ _ (by simp [chain])
  have g := CapGeometry.straight_cap dir base_a base_b (CapGeometry.support_of_vertices _ _ in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((9897849357733/200000000000000):ℝ)) flo budget_pos upper
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_12
end FifthStrict.LastCaps
