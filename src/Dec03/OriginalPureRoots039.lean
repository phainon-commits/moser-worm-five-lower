import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure599
def root : Box := [(0,75458536021636699),(282969510081137611,339563412097365133),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,5,0,2,3,1,5,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,5,0,2,3,4,5,0],.fan [1,72057594037927936,4,0,2,1,5,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,3,1,0,2,0],.fan [2,7497397598524672,4,6,2,1,5,0,64560196439403264,5,0,2,1,8,5,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [2,71080534900549120,4,0,2,3,5,0,977059137378816,4,6,2,3,5,0]],[9,10,11,11,1,3,4,12,6,13,0,13,14,12,12,12,12,12,15,1,1,1,12,6,4,16,2,12,6,4,17,17,4,16,2,17,3,17,6,3,12,6,4,0,0]⟩
theorem located : AngleRoots.atRoot 599 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 599 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure599
