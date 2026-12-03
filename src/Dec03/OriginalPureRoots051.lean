import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure293
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,8,1,5,6,0,0],.corner [1,72057594037927936,5,8,1,5,6,0,0] [6,5,0,0,0],.fan [1,72057594037927936,5,2,8,1,5,6,0],.corner [1,72057594037927936,5,8,1,5,6,0,0] [6,8,0,0,0],.fan [1,72057594037927936,6,5,6,0,2,8,1,2,1,4,1,1,0,1,0,0],.fan [1,72057594037927936,5,2,8,5,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,3,1,5,6,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,2,1,6,0,0],.fan [1,72057594037927936,5,2,1,5,6,0,0]],[9,10,10,5,10,6,11,12,13,13,5,13,13,5,7,3,14,5,14,5,15,5,10,6,16,2,1,10,6,1,17,6,1,18,0,19,19,19,9,18,20,0,1,16,2,19,6,4,19,6,4,19,6,4,0]⟩
theorem located : AngleRoots.atRoot 293 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 293 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure293
