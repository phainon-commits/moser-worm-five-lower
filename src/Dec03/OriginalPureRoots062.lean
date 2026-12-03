import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure613
def root : Box := [(0,75458536021636699),(282969510081137611,339563412097365133),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,2,1,5,0,0],.fan [1,72057594037927936,5,2,3,1,5,0,0],.fan [1,72057594037927936,5,2,3,1,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,6,0,2,3,1,8,5,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,3,1,0,2,0],.fan [1,72057594037927936,5,2,1,8,5,0,0],.fan [1,72057594037927936,4,2,3,5,0,0],.fan [2,54148470160108288,4,2,3,5,0,0,17909123877819648,5,2,3,8,5,0,0],.fan [3,41617439018890752,5,2,3,8,5,0,0,30053800371357440,4,2,3,5,0,0,386354647679744,4,2,8,5,0,0],.fan [1,72057594037927936,3,0,1,5,0],.fan [1,72057594037927936,5,2,3,8,5,0,0]],[9,10,11,12,3,13,6,4,4,14,2,9,6,15,0,15,16,9,9,9,9,17,1,1,9,6,4,14,2,9,6,4,18,19,19,20,1,19,6,4,19,3,14,2,19,6,4,3,21,22,1,21,6,21,6,6,4,0,0]⟩
theorem located : AngleRoots.atRoot 613 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 613 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure613
