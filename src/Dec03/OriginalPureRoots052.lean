import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure373
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,0,2,3,5,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,9,10,5,6,0],.fan [1,72057594037927936,7,0,9,8,10,11,5,6,2,0,3,1,1,9,1,0,0],.fan [1,72057594037927936,6,6,0,9,8,1,11,2,1,4,1,1,9,1,0,0],.fan [1,72057594037927936,5,0,9,1,5,6,0],.fan [1,72057594037927936,4,0,8,11,6,0],.fan [2,18564906620896256,5,0,9,8,11,6,0,53492687417031680,4,0,8,11,6,0],.fan [1,72057594037927936,4,0,2,10,4,0],.fan [1,72057594037927936,4,0,9,1,11,0],.fan [2,54175253015522048,5,0,9,3,11,4,0,17882341022405888,5,0,9,2,3,11,0],.fan [1,72057594037927936,4,0,9,3,11,0],.fan [1,72057594037927936,4,0,2,3,5,0],.fan [1,72057594037927936,3,0,1,6,0],.fan [1,72057594037927936,4,0,3,5,6,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,5,6,0]],[9,10,10,3,11,12,3,13,13,14,13,6,8,15,8,16,6,8,17,18,1,19,7,7,20,2,16,21,22,2,8,3,2,4,23,10,24,6,25,3,24,6,4,6,26,2,1,27,0,27,9,28,1,0,0]⟩
theorem located : AngleRoots.atRoot 373 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 373 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure373
