import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure315
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,4,0,2,10,11,0],.fan [1,72057594037927936,5,4,2,8,1,3,0],.corner [1,72057594037927936,5,4,0,2,10,11,0] [12,0,0],.fan [2,30647169143268352,5,0,2,8,1,4,0,41410424894659584,5,0,2,1,3,4,0],.fan [1,72057594037927936,6,1,3,4,0,2,8,2,0,3,1,1,3,1,0,0],.fan [1,72057594037927936,4,0,8,11,4,0],.fan [1,72057594037927936,5,0,2,8,5,4,0],.fan [1,72057594037927936,5,0,8,1,11,12,0],.fan [1,72057594037927936,6,11,4,0,9,2,1,2,1,4,1,1,0,1,0,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [2,38826411653750528,5,4,0,2,10,11,0,33231182384177408,6,0,2,10,11,3,4,2,1,5,1,1,10,1,0,0],.fan [1,72057594037927936,6,1,11,4,0,9,8,2,0,3,1,1,11,1,0,0],.fan [1,72057594037927936,4,0,9,1,11,0],.fan [1,72057594037927936,5,0,8,1,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,11,9,12,13,0,12,12,8,2,12,7,12,12,7,2,14,8,15,16,17,4,12,7,18,5,3,19,8,12,20,12,7,18,5,3,12,8,2,21,0,12,22,0,7,23,24,2,12,8,12,7,2,25,25,4,12,2,12,7,12,2,8,3,12,12,3,7,12,7,26,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 315 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 315 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure315
