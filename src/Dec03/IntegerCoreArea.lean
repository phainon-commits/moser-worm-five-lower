import Dec03.IntegerCapCore
open MoserWorm WormCoverage Set MeasureTheory
open scoped ENNReal
namespace FifthStrict.IntegerCaps

/-- Reversing a supporting edge of the positively oriented inner polygon puts all
    vertices on the nonpositive side. An area above budget forces an impossible cap
    even at the endpoint of that very edge. -/
def areaWall (core : Array Pt) : WallProof :=
  let a := cyclic core 1
  let b := cyclic core 0
  let u := diffG b a
  let base := crossG u a
  ⟨⟨-u.2,u.1,base+ceilingGrid-twiceArea core.toList⟩,a,b,core.toList⟩

def areaCheck (d : CutData) : Bool :=
  wallValid d.core (areaWall d.core) &&
    decide ((areaWall d.core).a ∈ d.core.toList ∧ ceilingGrid < twiceArea d.core.toList)

theorem integer_core_strict (d : CutData) (e : PlacementEvidence)
    (placed : placementOK d e = true) (passed : areaCheck d = true) :
    TerminalCutArea.Strict ⟨d.cutId,d.native⟩ := by
  obtain ⟨wall,da⟩ := Bool.and_eq_true_iff.mp passed
  obtain ⟨ha,large⟩ := of_decide_eq_true da
  intro p g inside
  by_contra! small
  have cmp : U4 ≤ gridBudget := by
    convert grid_above using 1 <;> norm_num [gridBudget,ceilingGrid]
  have up : volume (normHull5 p g) ≤ ENNReal.ofReal gridBudget := by
    rw [←normArea_volume]
    exact ENNReal.ofReal_le_ofReal (small.trans cmp)
  have core := core_inside placed p g inside
  have impossible := wall_sound wall (normHull5_convex p g) core up _ (core _ ha)
  have lt : (ceilingGrid:ℝ) < (twiceArea d.core.toList:ℝ) := by exact_mod_cast large
  simp only [Holds,areaWall,diffG,crossG,planeG,Int.cast_add,Int.cast_sub,Int.cast_neg,
    Int.cast_mul] at impossible
  push_cast at impossible
  nlinarith
#print axioms integer_core_strict
end FifthStrict.IntegerCaps
