import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure598
def root : Box := [(0,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,6,6,0,7,2,3,4,2,3,5,1,1,3,1,0,0],.fan [1,72057594037927936,4,0,7,3,5,0],.fan [1,72057594037927936,4,0,2,1,5,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,3,1,0,2,0],.fan [1,72057594037927936,5,0,2,1,5,6,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [2,43146406858461952,5,0,7,2,3,5,0,28911187179465984,5,6,0,7,2,3,0],.fan [2,70994647603024128,5,6,0,2,3,5,0,1062946434903808,4,6,0,2,3,0]],[9,10,11,1,3,12,6,13,0,13,14,12,12,15,12,1,12,6,4,16,2,12,6,4,17,17,5,3,18,18,3,6,4,0,0]⟩
theorem located : AngleRoots.atRoot 598 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 598 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure598
