import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure347
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,7,8,1,6,0,0],.fan [2,57988101554718720,5,7,2,1,4,6,0,14069492483209216,5,7,8,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,4,0],.corner [1,72057594037927936,6,0,7,8,1,3,6,0] [2,0,0],.fan [1,72057594037927936,6,0,7,8,1,3,6,0],.fan [1,72057594037927936,5,0,8,1,11,6,0],.fan [1,72057594037927936,4,0,8,1,11,0],.fan [1,72057594037927936,4,0,8,11,6,0],.fan [1,72057594037927936,4,0,8,3,6,0],.fan [3,36729513554878976,7,0,7,8,2,1,4,6,2,0,4,1,1,7,1,0,0,13535717675642112,6,7,8,1,3,6,0,2,1,4,1,1,1,1,0,0,21792362807406848,6,5,6,0,7,2,1,2,2,5,1,1,7,1,0,0],.fan [1,72057594037927936,5,0,8,1,3,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,11,9,12,13,1,14,12,12,12,12,12,15,15,16,4,17,2,1,18,8,6,19,7,20,3,5,1,5,6,21,1,11,22,23,20,3,19,7,19,7,6,14,4,1,23,23,3,23,4,24,7,1,5,25,2,6,5,6,9,4,1,0,0]⟩
theorem located : AngleRoots.atRoot 347 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 347 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure347
