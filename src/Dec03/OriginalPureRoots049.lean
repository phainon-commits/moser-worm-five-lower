import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure101
def root : Box := [(0,75458536021636699),(56593902016227522,113187804032455044),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,2,1,7,0,0],.fan [1,72057594037927936,5,9,10,1,7,0,0],.fan [1,72057594037927936,4,9,1,7,0,0],.fan [1,72057594037927936,5,2,3,1,7,0,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,3,1,0,2,0],.fan [2,60202342547014400,4,2,1,7,0,0,11855251490913536,4,2,1,4,0,0],.corner [1,72057594037927936,5,2,1,6,7,0,0] [6,5,0,0,0],.fan [1,72057594037927936,4,2,3,7,0,0],.fan [3,51581072819980288,4,2,3,7,0,0,19620951030603008,5,2,3,6,7,0,0,855570187344640,4,2,6,7,0,0],.corner [2,57440350063584512,4,2,3,7,0,0,14617243974343424,5,2,5,3,7,0,0] [6,0,0]],[9,10,11,2,12,13,14,3,4,8,4,15,2,9,6,16,0,16,17,9,9,9,18,19,1,1,9,6,4,15,2,9,6,4,9,6,20,21,22,4,20,3,15,2,20,6,4,20,6,3,4,0,0]⟩
theorem located : AngleRoots.atRoot 101 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 101 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure101
