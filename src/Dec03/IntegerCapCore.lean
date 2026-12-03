import Dec03.IntegerCapRect
import Dec03.IntegerCapBudget
open MoserWorm MoserWorm.LowerBound MoserWorm.LowerBound.Certificate WormCoverage Set MeasureTheory
open scoped ENNReal
namespace FifthStrict.IntegerCaps
open IntegerCapRect

abbrev Edges := Int × Int × Int × Int
def edges (d : NativeRect) : Edges := (d.1.lo,d.1.hi,d.2.lo,d.2.hi)
def stored (rs : Array Edges) (j : Fin 13) : Edges := rs.getD j.val (0,0,0,0)
def toRect (z : Edges) : Inner.Rect := ⟨ratGrid z.1,ratGrid z.2.1,ratGrid z.2.2.1,ratGrid z.2.2.2⟩
def coreQ (p : Pt) : Inner.PQ := ((p.1:ℚ)/10000000,(p.2:ℚ)/10000000)

structure CornerChoice where
  point : Pt
  ff : Inner.Triple
  ft : Inner.Triple
  tf : Inner.Triple
  tt : Inner.Triple

def useChoice (v : CornerChoice) (a b : Bool) :=
  if a then (if b then v.tt else v.tf) else (if b then v.ft else v.ff)
def trianglesFit (rs : Array Edges) (v : CornerChoice) : Bool :=
  decide (∀ a b, Inner.triCheck (fun j => Inner.cornerQ (toRect (stored rs j)) a b)
    (coreQ v.point) (useChoice v a b))

structure PlacementEvidence where
  rects : Array Edges
  choices : List CornerChoice

def placementOK (d : CutData) (e : PlacementEvidence) : Bool :=
  match unpack d.native with
  | none => false
  | some b => anglesValid b &&
      (List.finRange 13).all (fun j => decide (edges (rect b j) = stored e.rects j)) &&
      d.core.toList.all (fun v => e.choices.any (fun t => decide (t.point=v) && trianglesFit e.rects t))

private theorem pos_core (v : Pt) : Inner.plane (coreQ v) = planeG v := by
  apply Complex.ext <;> simp [Inner.plane,coreQ,planeG]

theorem core_inside {d : CutData} {e : PlacementEvidence} (checked : placementOK d e = true)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p d.native) :
    ∀ v ∈ d.core.toList, planeG v ∈ normHull5 p w := by
  unfold placementOK at checked
  cases hu : unpack d.native with
  | none => simp [hu] at checked
  | some b =>
    rw [hu] at checked
    obtain ⟨left,core⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨angles,positions⟩ := Bool.and_eq_true_iff.mp left
    have inside' : inBox nativeReal (nativeCoord p) 0 (VerticalPairs.native b) := (unpack_back hu).symm ▸ inside
    have enclosed (j : Fin 13) : Inner.insideRect (toRect (stored e.rects j)) (VerticalPairs.actual b p j) := by
      have eq : edges (rect b j) = stored e.rects j := of_decide_eq_true ((List.all_eq_true.mp positions) j (List.mem_finRange j))
      rw [←eq]
      exact IntegerCapRect.sound b p j angles inside'
    have sub : placementHull p ⊆ normHull5 p w := by
      rw [←hull_of_labels]
      exact native4_subset5 p w
    have closed : IsClosed (normHull5 p w) :=
      (((placedVertices_finite p).union ((List.finite_toSet wormVertices).image w)).isCompact_convexHull ℝ).isClosed
    intro v hv
    obtain ⟨c,_,passes⟩ := List.any_eq_true.mp ((List.all_eq_true.mp core) v hv)
    obtain ⟨id,tri⟩ := Bool.and_eq_true_iff.mp passes
    rw [←of_decide_eq_true id,←pos_core]
    exact Inner.inner_of_corners _ _ (useChoice c) (of_decide_eq_true tri)
      (normHull5_convex p w) closed (VerticalPairs.actual b p)
      (fun j => sub (VerticalPairs.actual_mem b p j)) enclosed

theorem real_cut (d : CutData) (e : PlacementEvidence) (angular : boundCheck d = true)
    (budget : provesCore d = true) (placement : placementOK d e = true) :
    TerminalCutArea.Strict ⟨d.cutId,d.native⟩ := by
  intro p w inside
  by_contra! small
  have cmp : U4 ≤ gridBudget := by
    convert grid_above using 1 <;> norm_num [gridBudget,ceilingGrid]
  apply from_core d angular budget (normHull5 p w) w (normHull5_convex p w)
    (fun z hz => worm_subset5 p w ⟨z,hz,rfl⟩) (core_inside placement p w inside)
  rw [←normArea_volume]
  exact ENNReal.ofReal_le_ofReal (small.trans cmp)
#print axioms core_inside
#print axioms real_cut
end FifthStrict.IntegerCaps
