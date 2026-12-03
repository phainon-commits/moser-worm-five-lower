import Cloud.Joint.Eliminate
import Cloud.Joint.Rotation
open MoserWorm MeasureTheory Set
open scoped ENNReal
namespace FifthStrict.CloudJoint
open IntegerCaps _root_.Cloud.Joint.Rotation CircleChart

structure ArcData where
  c : Cell
  rs : Fin 13 → Inner.Rect
  vertices : List CornerChoice
  walls : List (Wall × Pt)
  proof : Program

def mapped (a : ArcData) := a.vertices.map CornerChoice.point
def atlas (d : CutData) (a : ArcData) : List V :=
  (d.core.toList.map fun v => (false,v)) ++ ((mapped a).map fun v => (true,v))

def arcOK (d : CutData) (a : ArcData) : Bool :=
  decide (rectCheck a.c a.rs) &&
    a.vertices.all (fun v => decide (vertexCheck a.rs v.point (useChoice v))) &&
    initialOK d (mapped a) a.walls &&
    verify (atlas d a) (a.walls.map fun z => wallForm z.1 z.2) a.proof

theorem arc_sound {d : CutData} {e : PlacementEvidence} (placement : placementOK d e = true)
    (hc : provesCore d = true) (a : ArcData) (ok : arcOK d a = true)
    (p : Placement) (g : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p d.native)
    (small : normArea5 p g ≤ U4) (t : ℝ) (b : ℂ)
    (pose : ∀ z, g z = unitParam t * (turn a.c.quarter * flip (a.c.hand.val=1) z) + b)
    (tl : (a.c.index:ℝ) ≤ a.c.denominator*t)
    (tu : (a.c.denominator:ℝ)*t ≤ a.c.index+1) : False := by
  obtain ⟨prev,program⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prev,allowed⟩ := Bool.and_eq_true_iff.mp prev
  obtain ⟨rect,verts⟩ := Bool.and_eq_true_iff.mp prev
  let B := shift a.c t b
  let x := 10000000*B.re
  let y := 10000000*B.im
  have fixed := core_inside placement p g inside
  have translate (q : Pt) : pos (true,q) x y = planeG q+B := by
    apply Complex.ext <;> simp [pos,planeG,x,y] <;> ring
  have moved : ∀ q ∈ mapped a, pos (true,q) x y ∈ normHull5 p g := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    rw [translate]
    exact vertex_inside p g a.c t b pose tl tu (of_decide_eq_true rect) w.point (useChoice w)
      (of_decide_eq_true ((List.all_eq_true.mp verts) _ hw))
  have all : ∀ v ∈ atlas d a, pos v x y ∈ normHull5 p g := by
    intro v hv
    rcases List.mem_append.mp hv with l | r
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp l
      simpa [pos,planeG] using fixed q hq
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
      exact moved q hq
  have cmp : U4 ≤ gridBudget := by
    convert grid_above using 1 <;> norm_num [gridBudget,ceilingGrid]
  have upper : volume (normHull5 p g) ≤ ENNReal.ofReal gridBudget := by
    rw [←normArea_volume]
    exact ENNReal.ofReal_le_ofReal (small.trans cmp)
  exact verify_sound (normHull5_convex p g) upper all a.proof _ program
    (initial_sound (normHull5_convex p g) upper hc fixed moved allowed)

#print axioms arc_sound
end FifthStrict.CloudJoint
