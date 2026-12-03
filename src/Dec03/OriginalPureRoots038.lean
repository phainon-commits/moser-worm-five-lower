import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure485
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,6,12,1,5,6,10,11,1,1,0],.fan [1,72057594037927936,4,11,8,1,6,0],.fan [1,72057594037927936,5,11,12,1,5,6,0],.fan [1,72057594037927936,4,11,8,5,6,0],.fan [1,72057594037927936,5,11,8,3,5,6,0],.fan [1,72057594037927936,4,11,12,1,6,0],.fan [1,72057594037927936,5,11,12,1,5,10,0],.fan [1,72057594037927936,4,11,12,8,5,0],.fan [3,41111756889632768,5,11,8,3,5,6,0,16144504554913024,5,11,7,3,5,6,0,14801332593382144,5,11,12,3,5,4,0],.fan [1,72057594037927936,5,11,8,1,5,6,0],.fan [1,72057594037927936,4,12,1,6,0,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,12,1,6,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,5,6,0]],[9,10,9,11,12,2,13,6,14,5,15,3,1,16,17,7,17,5,18,5,16,6,19,3,20,2,1,21,22,23,3,24,6,8,7,2,1,25,0,25,9,26,1,0,0]⟩
theorem located : AngleRoots.atRoot 485 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 485 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure485
