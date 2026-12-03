import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure840
def root : Box := [(0,75458536021636699),(339563412097365133,396157314113592655),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,7,1,4,0,0],.fan [1,72057594037927936,4,6,1,4,0,0],.fan [1,72057594037927936,5,6,7,1,4,0,0],.corner [2,3627905615465472,5,6,3,1,4,5,0,68429688422462464,5,6,7,1,4,0,0] [0],.fan [1,72057594037927936,5,9,6,1,4,5,0],.fan [1,72057594037927936,4,5,6,1,4,0],.fan [2,13156495627870720,5,0,6,1,4,5,0,58901098410057216,5,6,7,1,4,0,0],.fan [1,72057594037927936,5,6,3,4,5,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,7,1,3,4,0,0]],[9,10,10,11,12,13,14,15,5,7,16,3,1,1,6,10,4,17,2,10,1,6,10,4,6,9,4,18,0,18,19,19,3,19,4,20,4,0,0]⟩
theorem located : AngleRoots.atRoot 840 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 840 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure840
