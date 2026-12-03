import LastFanCertificate

open MoserWorm
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan
open LastRect
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- A two-row alternative for archived cell 7/path 101111, with the original cutoff. -/
def firstRows : List W := [⟨(32061/50000),⟨4,-1,0,3,[9,8,10,3],[12,6,4,3]⟩⟩,⟨(17939/50000),⟨1,-2,0,2,[2],[12,6,11,3,10,2]⟩⟩]

def firstBound : ℚ := 17245410453907982/72057594037927936

theorem first_geom : firstRows.all (rowCheck (targets 0))=true := by decide +kernel
theorem first_weight : (firstRows.map W.weight).sum=1 := by decide +kernel
#print axioms first_geom

theorem first_num :
    firstBound ≤ lower (collect (mixPoly (sourceBoxes 0) (sourceAngles 0) firstRows)) := by
  decide +kernel
#print axioms first_num

theorem first_lower (p : Placement) (h : InRaw (sourceBoxes 0) p) :
    (firstBound : ℝ) ≤ placementArea p :=
  certificate_sound (actualAngleChecks 0) p h (targets 0) (actual_inside 0 p h)
    firstRows first_geom first_weight firstBound first_num

#print axioms first_lower
end MoserWorm.GlobalStrict.Four.LastFan

