import Dec03.IntegerCaps
import Dec03.TerminalCutArea
import GridRigid

open MoserWorm WormCoverage FifthGridMap FifthGridSupport FifthGridRigid
open FifthStrict.CircleChart
namespace FifthStrict.IntegerCaps

abbrev Pt := Int × Int
structure Wall where
  nx : Int
  ny : Int
  bound : Int
  deriving DecidableEq

def wallOf (e : Probe) : Wall := ⟨e.nx,e.ny,e.bound⟩
def crossG (a b : Pt) : Int := a.1*b.2-a.2*b.1
def cyclic (core : Array Pt) (j : Nat) := core.getD (j%core.size) (0,0)
def crossSum (core : Array Pt) (j m : Nat) : Int :=
  ((List.range m).map fun k => crossG (cyclic core (j+k)) (cyclic core (j+k+1))).sum
def ceilingGrid : Int := 47887805927131
theorem grid_above : U4 ≤ (ceilingGrid:ℝ)/(2*10000000^2) := by
  norm_num [U4,U4Q,ceilingGrid]

def coreWalls (core : Array Pt) : List Wall :=
  let slack := ceilingGrid - crossSum core 0 core.size
  (List.range core.size).flatMap fun j =>
    (List.range (core.size-1)).map fun m =>
      let a := cyclic core j
      let b := cyclic core (j+m+1)
      ⟨b.2-a.2,a.1-b.1,crossSum core j (m+1)+slack⟩

def wallsOf : Tree → List Wall
  | .leaf q => [wallOf q.a,wallOf q.b,wallOf q.c]
  | .fork l r => wallsOf l ++ wallsOf r

structure CutData where
  cutId : Nat
  native : Box
  core : Array Pt
  charts : List Tree

def boundCheck (d : CutData) : Bool :=
  let walls := coreWalls d.core
  decide (3 ≤ d.core.size) && chartsOk d.charts &&
    (d.charts.flatMap wallsOf).all (fun w => decide (w ∈ walls))

def Holds (w : Wall) (z : ℂ) : Prop :=
  (w.nx:ℝ)*(10000000*z.re)+(w.ny:ℝ)*(10000000*z.im) ≤ w.bound

private theorem placed_probe (e : Probe) (g : ℂ ≃ᵢ ℂ) (h : Fin 2) (k : Fin 4)
    (t : ℝ) (b : ℂ)
    (hg : ∀ z, g z = unitParam t * (CircleChart.turn k * CircleChart.flip (h.val=1) z) + b)
    (hw : Holds (wallOf e) (g (FifthGridPlaced.point e.vertex))) :
    let B := unitParam t * (CircleChart.turn k * CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
    Permitted e h k t (10000000*B.re) (10000000*B.im) := by
  let B := unitParam t * (CircleChart.turn k * CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
  change Permitted e h k t (10000000*B.re) (10000000*B.im)
  unfold Holds at hw
  rw [hg,placed_point_chart] at hw
  change (e.nx:ℝ)*(10000000*(unitParam t*(chartComplex h k e.vertex / 10000000)+B).re) +
    (e.ny:ℝ)*(10000000*(unitParam t*(chartComplex h k e.vertex / 10000000)+B).im) ≤ e.bound at hw
  rw [←FifthCapGeometry.position_x,←FifthCapGeometry.position_y] at hw
  have nz : (1+t^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  unfold Permitted
  calc
    _ = ((e.nx:ℝ)*FifthCapRows.xx h k e.vertex t (10000000*B.re) +
       (e.ny:ℝ)*FifthCapRows.yy h k e.vertex t (10000000*B.im))*(1+t^2) := by
         simp only [dot,quarterDot,FifthCapRows.xx,FifthCapRows.yy]
         push_cast
         field_simp
         ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

theorem ruled_out (d : CutData) (ok : boundCheck d = true) (K : Set ℂ) (g : ℂ ≃ᵢ ℂ)
    (conv : Convex ℝ K) (worm : ∀ z ∈ wormVertices, g z ∈ K)
    (caps : ∀ w ∈ coreWalls d.core, ∀ z ∈ K, Holds w z) : False := by
  obtain ⟨first,listed⟩ := Bool.and_eq_true_iff.mp ok
  have angular := (Bool.and_eq_true_iff.mp first).2
  obtain ⟨hand,k,t,b,t0,t1,hg⟩ := all_rigid_motions g
  let h : Fin 2 := ⟨if hand then 1 else 0,by cases hand <;> decide⟩
  have hh : (decide (h.val=1)) = hand := by cases hand <;> simp [h]
  have hg' : ∀ z, g z = unitParam t * (CircleChart.turn k * CircleChart.flip (h.val=1) z) + b := by simpa [hh] using hg
  let B := unitParam t * (CircleChart.turn k * CircleChart.flip (h.val=1) (toPlane FifthGridWitness.center)) + b
  obtain ⟨s,addr,excluded⟩ := all_angles angular h.isLt k.isLt t (10000000*B.re) (10000000*B.im) t0 t1
  have certified : ∀ w ∈ wallsOf s, w ∈ coreWalls d.core := by
    intro w hw
    exact of_decide_eq_true ((List.all_eq_true.mp listed) w
      (List.mem_flatMap.mpr ⟨s,List.mem_of_getElem? addr,hw⟩))
  have fitting (e : Probe) (hc : wallOf e ∈ coreWalls d.core) :
      Permitted e h k t (10000000*B.re) (10000000*B.im) :=
    placed_probe e g h k t b hg' (caps _ hc _ (in_convex_container g K conv worm e.vertex))
  apply excluded
  clear addr excluded
  induction s with
  | leaf q =>
    exact ⟨fitting _ (certified _ (by simp [wallsOf])),fitting _ (certified _ (by simp [wallsOf])),
      fitting _ (certified _ (by simp [wallsOf]))⟩
  | fork l r il ir =>
    exact ⟨il (fun w hw => certified w (List.mem_append_left _ hw)),
      ir (fun w hw => certified w (List.mem_append_right _ hw))⟩

theorem actual_if_caps (d : CutData) (ok : boundCheck d = true)
    (geometry : ∀ (p : Placement) (g : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p d.native →
      normArea5 p g ≤ U4 → ∀ w ∈ coreWalls d.core, ∀ z ∈ normHull5 p g, Holds w z)
    (p : Placement) (g : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p d.native) :
    U4 < normArea5 p g := by
  by_contra! small
  apply ruled_out d ok (normHull5 p g) g (convex_convexHull ℝ _) _ (geometry p g inside small)
  intro z hz
  exact subset_convexHull ℝ _ (Or.inr ⟨z,hz,rfl⟩)
#print axioms ruled_out
#print axioms actual_if_caps
end FifthStrict.IntegerCaps
