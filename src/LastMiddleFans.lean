import LastFanCertificate

open MoserWorm
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan
open LastRect
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- A two-row alternative for archived cell 7/path 10001, with the original cutoff. -/
def middleRows : List W :=
  [⟨3/10,⟨1,-2,0,8,[9,7,8],[12,6,11,1,8]⟩⟩,
   ⟨7/10,⟨1,-2,0,8,[9,7,8],[12,6,1,10,8]⟩⟩]

def middleBound : ℚ := 17249516290495814/72057594037927936

theorem middle_geom : middleRows.all (rowCheck (targets 1))=true := by decide +kernel
theorem middle_weight : (middleRows.map W.weight).sum=1 := by decide +kernel
#print axioms middle_geom

theorem middle_num :
    middleBound ≤ lower (collect (mixPoly (sourceBoxes 1) (sourceAngles 1) middleRows)) := by
  decide +kernel
#print axioms middle_num

theorem middle_lower (p : Placement) (h : InRaw (sourceBoxes 1) p) :
    (middleBound : ℝ) ≤ placementArea p :=
  certificate_sound (actualAngleChecks 1) p h (targets 1) (actual_inside 1 p h)
    middleRows middle_geom middle_weight middleBound middle_num

#print axioms middle_lower
end MoserWorm.GlobalStrict.Four.LastFan

