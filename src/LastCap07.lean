import LastCapBase
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem u_eq : (core1 3-core1 5) = plane ((1705397/2000000),(-379643/10000000)) := by
  rw [core1_val3,core1_val5]; apply Complex.ext <;> norm_num [plane]
private theorem dir : (core1 3-core1 5) ≠ 0 := by
  rw [u_eq]; intro he
  have bad := congrArg Complex.re he
  norm_num [plane] at bad
private theorem base_a : cross (core1 3-core1 5) (core1 5) = (1898090422117/100000000000000) := by
  rw [u_eq,core1_val5]; norm_num [plane,cross]
private theorem base_b : cross (core1 3-core1 5) (core1 3) = (1898090422117/100000000000000) := by
  rw [u_eq,core1_val3]; norm_num [plane,cross]
private theorem scale (x : ℂ) : (379643:ℝ)*(10000000*x.re)+(8526985:ℝ)*(10000000*x.im) = (10000000:ℝ)^2 * cross (core1 3-core1 5) x := by
  rw [u_eq]; norm_num [plane,cross] <;> ring

private noncomputable def chain := [core1 5,core1 0,core1 1,core1 2,core1 3]
private theorem cond : FanConditions chain := by
  refine ⟨by decide,?_,?_⟩
  · intro i h1 h2
    change i < 5 at h2
    interval_cases i <;> norm_num [chain,core1_val0, core1_val1, core1_val2, core1_val3, core1_val4, core1_val5,cross]
  · intro i h1 h2
    change i+1 < 5 at h2
    have ub : i < 4 := by omega
    interval_cases i <;> norm_num [chain,core1_val0, core1_val1, core1_val2, core1_val3, core1_val4, core1_val5,cross]
private theorem area_val : shoelace chain = (41515362632443/200000000000000) := by
  norm_num [shoelace,chain,core1_val0, core1_val1, core1_val2, core1_val3, core1_val4, core1_val5,Finset.sum_range_succ,cross]
private theorem in_half : ∀ p ∈ chain, cross (core1 3-core1 5) p ≤ (1898090422117/100000000000000) := by
  intro p hp; simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rw [u_eq] <;> norm_num [core1_val0, core1_val1, core1_val2, core1_val3, core1_val4, core1_val5,plane,cross]

theorem cap_7 (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect1 i) (vtx i))
    {H : Set ℂ} (sub : convexHull ℝ (range vtx) ⊆ H) (conv : Convex ℝ H)
    (upper : volume H ≤ ENNReal.ofReal budget) (x : ℂ) (hx : x ∈ H) :
    (379643:ℝ)*(10000000*x.re)+(8526985:ℝ)*(10000000*x.im) ≤ (2584541801053470760058766440164143187018198613018091091953914935688515799479035281710730150589/312500000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  let K := convexHull ℝ {x | x ∈ chain}
  have subset : K ⊆ H := by
    apply convexHull_min _ conv
    intro p hp
    change p ∈ chain at hp
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sub <;> exact core1_inside vtx enclose _
  have flo := (fan_shoelace_pos_le_volume chain cond (convex_convexHull ℝ {x | x ∈ chain})
    (fun p hp => subset_convexHull ℝ _ hp)).2
  rw [area_val] at flo
  have memA : core1 5 ∈ K := subset_convexHull ℝ _ (by simp [chain])
  have memB : core1 3 ∈ K := subset_convexHull ℝ _ (by simp [chain])
  have g := CapGeometry.straight_cap dir base_a base_b (CapGeometry.support_of_vertices _ _ in_half)
    subset conv memA memB hx (by norm_num : 0 ≤ ((41515362632443/200000000000000):ℝ)) flo budget_pos upper
  rw [scale]
  norm_num [budget,U4,U4Q] at g ⊢
  linarith
#print axioms cap_7
end FifthStrict.LastCaps
