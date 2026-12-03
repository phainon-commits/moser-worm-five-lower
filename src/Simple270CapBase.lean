import CapBounds
import Simple270Core
open FifthStrict FifthStrict.Inner FifthSimple270 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthSimple270Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := U4+1/2^32
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 9) := plane (points j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i)) (j : Fin 9) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-1249983/2500000),(1/500000)⟩ : ℂ) := by
  unfold core0
  rw [show points 0 = ((-1249983/2500000),(1/500000)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(-4617277/10000000),(-4431/2500000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-4617277/10000000),(-4431/2500000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(68607/2000000),(-5279/2000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((68607/2000000),(-5279/2000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(1249967/2500000),(1/500000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((1249967/2500000),(1/500000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(72811/200000),(928129/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((72811/200000),(928129/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-16383/2500000),(3275911/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-16383/2500000),(3275911/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val6 : core0 6 = (⟨(-1060279/5000000),(134493/312500)⟩ : ℂ) := by
  unfold core0
  rw [show points 6 = ((-1060279/5000000),(134493/312500)) by decide +kernel]
  norm_num [plane]
theorem core0_val7 : core0 7 = (⟨(-3392849/10000000),(1652011/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 7 = ((-3392849/10000000),(1652011/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val8 : core0 8 = (⟨(-228533/500000),(933847/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 8 = ((-228533/500000),(933847/10000000)) by decide +kernel]
  norm_num [plane]
end FifthSimple270Caps

