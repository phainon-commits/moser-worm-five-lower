import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure1003
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,4,0,6,1,10,0],.corner [3,44406141119790336,4,0,6,1,4,0,25167948723690240,5,0,5,6,1,4,0,2483504194447360,5,0,5,6,7,4,0] [6,0,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,11,2,6,3,10,0],.fan [2,35521159502202112,5,0,6,7,8,10,0,36536434535725824,6,7,10,11,0,5,6,0],.corner [1,72057594037927936,5,0,2,6,3,4,0] [6,0,0],.fan [1,72057594037927936,5,0,6,7,8,10,0],.fan [1,72057594037927936,5,0,5,6,7,10,0],.fan [1,72057594037927936,5,0,6,7,3,4,0],.fan [1,72057594037927936,4,0,2,7,4,0],.corner [1,72057594037927936,5,0,2,6,7,3,0] [5,0,0],.fan [1,72057594037927936,5,11,0,6,7,10,0],.fan [1,72057594037927936,5,0,6,1,3,4,0]],[9,10,11,12,6,2,13,4,1,14,0,14,9,10,11,15,16,3,17,18,19,19,3,19,19,3,7,20,21,1,8,22,4,23,24,0,5,2,7,25,8,16,3,5,26,4,6,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 1003 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 1003 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure1003
