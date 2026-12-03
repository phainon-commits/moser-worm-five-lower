import CapBounds
open FifthStrict.Inner FifthStrict.LastKernels Set MeasureTheory Complex MoserWorm
open scoped ENNReal
namespace FifthStrict.LastCaps
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def budget : ℝ := U4+1/2^32
theorem budget_pos : 0 ≤ budget := by norm_num [budget,U4,U4Q]
def qcross (u v : PQ) := u.1*v.2-u.2*v.1
theorem cross_plane (u v : PQ) : cross (plane u) (plane v) = (qcross u v : ℝ) := by simp [plane,cross,qcross]

noncomputable def core0 (j : Fin 5) := plane (points0 j)
theorem core0_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect0 i) (vtx i)) (j : Fin 5) :
    core0 j ∈ convexHull ℝ (range vtx) :=
  inner0 (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core0_val0 : core0 0 = (⟨(-2499963/5000000),(-1/2000000)⟩ : ℂ) := by
  unfold core0
  rw [show points0 0 = ((-2499963/5000000),(-1/2000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val1 : core0 1 = (⟨(1736583/10000000),(-754391/2000000)⟩ : ℂ) := by
  unfold core0
  rw [show points0 1 = ((1736583/10000000),(-754391/2000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val2 : core0 2 = (⟨(2499937/5000000),(-1/2000000)⟩ : ℂ) := by
  unfold core0
  rw [show points0 2 = ((2499937/5000000),(-1/2000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val3 : core0 3 = (⟨(97461/10000000),(465967/5000000)⟩ : ℂ) := by
  unfold core0
  rw [show points0 3 = ((97461/10000000),(465967/5000000)) by decide +kernel]
  norm_num [plane]
theorem core0_val4 : core0 4 = (⟨(-440889/1250000),(379637/10000000)⟩ : ℂ) := by
  unfold core0
  rw [show points0 4 = ((-440889/1250000),(379637/10000000)) by decide +kernel]
  norm_num [plane]

noncomputable def core1 (j : Fin 6) := plane (points1 j)
theorem core1_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect1 i) (vtx i)) (j : Fin 6) :
    core1 j ∈ convexHull ℝ (range vtx) :=
  inner1 (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core1_val0 : core1 0 = (⟨(-2499963/5000000),(-9/10000000)⟩ : ℂ) := by
  unfold core1
  rw [show points1 0 = ((-2499963/5000000),(-9/10000000)) by decide +kernel]
  norm_num [plane]
theorem core1_val1 : core1 1 = (⟨(-117321/1000000),(-26831/125000)⟩ : ℂ) := by
  unfold core1
  rw [show points1 1 = ((-117321/1000000),(-26831/125000)) by decide +kernel]
  norm_num [plane]
theorem core1_val2 : core1 2 = (⟨(1724807/10000000),(-3771959/10000000)⟩ : ℂ) := by
  unfold core1
  rw [show points1 2 = ((1724807/10000000),(-3771959/10000000)) by decide +kernel]
  norm_num [plane]
theorem core1_val3 : core1 3 = (⟨(2499937/5000000),(-9/10000000)⟩ : ℂ) := by
  unfold core1
  rw [show points1 3 = ((2499937/5000000),(-9/10000000)) by decide +kernel]
  norm_num [plane]
theorem core1_val4 : core1 4 = (⟨(10711/1250000),(931929/10000000)⟩ : ℂ) := by
  unfold core1
  rw [show points1 4 = ((10711/1250000),(931929/10000000)) by decide +kernel]
  norm_num [plane]
theorem core1_val5 : core1 5 = (⟨(-3527111/10000000),(189817/5000000)⟩ : ℂ) := by
  unfold core1
  rw [show points1 5 = ((-3527111/10000000),(189817/5000000)) by decide +kernel]
  norm_num [plane]

noncomputable def core2 (j : Fin 7) := plane (points2 j)
theorem core2_inside (vtx : Fin 13 → ℂ) (enclose : ∀ i, insideRect (rect2 i) (vtx i)) (j : Fin 7) :
    core2 j ∈ convexHull ℝ (range vtx) :=
  inner2 (convex_convexHull ℝ (range vtx)) ((finite_range vtx).isCompact_convexHull ℝ).isClosed
    vtx (fun i => subset_convexHull ℝ _ (mem_range_self i)) enclose
    (subset_convexHull ℝ _ (mem_range_self j))
theorem core2_val0 : core2 0 = (⟨(-4999923/10000000),(-7/10000000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 0 = ((-4999923/10000000),(-7/10000000)) by decide +kernel]
  norm_num [plane]
theorem core2_val1 : core2 1 = (⟨(-46399/400000),(-107489/500000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 1 = ((-46399/400000),(-107489/500000)) by decide +kernel]
  norm_num [plane]
theorem core2_val2 : core2 2 = (⟨(1732579/10000000),(-3766367/10000000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 2 = ((1732579/10000000),(-3766367/10000000)) by decide +kernel]
  norm_num [plane]
theorem core2_val3 : core2 3 = (⟨(4999877/10000000),(-7/10000000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 3 = ((4999877/10000000),(-7/10000000)) by decide +kernel]
  norm_num [plane]
theorem core2_val4 : core2 4 = (⟨(78699/10000000),(933257/10000000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 4 = ((78699/10000000),(933257/10000000)) by decide +kernel]
  norm_num [plane]
theorem core2_val5 : core2 5 = (⟨(16079/2500000),(934337/10000000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 5 = ((16079/2500000),(934337/10000000)) by decide +kernel]
  norm_num [plane]
theorem core2_val6 : core2 6 = (⟨(-3527109/10000000),(94909/2500000)⟩ : ℂ) := by
  unfold core2
  rw [show points2 6 = ((-3527109/10000000),(94909/2500000)) by decide +kernel]
  norm_num [plane]
end FifthStrict.LastCaps
