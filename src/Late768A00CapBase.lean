import CapBounds
import Late768A00Core
open FifthStrict FifthStrict.Inner FifthLate768A00 Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthLate768A00Caps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := U4+1/2^32
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 6) := plane (points j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect i) (vtx i)) (j : Fin 6) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-1/2),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 0 = ((-1/2),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(-932711/2500000),(-2797611/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 1 = ((-932711/2500000),(-2797611/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(-2083603/10000000),(-1957251/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 2 = ((-2083603/10000000),(-1957251/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(3395957/10000000),(-895249/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 3 = ((3395957/10000000),(-895249/10000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(4999999/10000000),(0)⟩ : ℂ) := by
  unfold core0
  rw [show points 4 = ((4999999/10000000),(0)) by decide +kernel]
  norm_num [plane]
theorem core0_val5 : core0 5 = (⟨(-270107/625000),(273159/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points 5 = ((-270107/625000),(273159/5000000)) by decide +kernel]
  norm_num [plane]
end FifthLate768A00Caps
