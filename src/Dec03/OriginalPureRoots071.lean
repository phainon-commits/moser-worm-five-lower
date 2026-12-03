import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure859
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,6,1,4,0,0],.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,5,6,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,5,6,1,8,0,0],.corner [1,72057594037927936,5,5,6,1,8,0,0] [6,0,5,0,0],.fan [1,72057594037927936,4,5,6,11,8,0],.fan [1,72057594037927936,4,5,6,1,8,0],.corner [1,72057594037927936,5,5,6,1,8,0,0] [8,0,0],.fan [1,72057594037927936,5,0,5,2,1,4,0],.fan [1,72057594037927936,4,5,2,3,4,0],.corner [1,72057594037927936,5,5,6,1,8,0,0] [6,0,8,0,0]],[9,9,9,10,11,12,0,1,13,2,6,9,4,6,9,4,6,9,4,12,10,11,14,14,14,5,6,14,15,14,16,17,18,18,5,5,5,19,20,3,21,21,5,5,21,21,5,21,21,5,5,5,5,6,13,2,1,6,1,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 859 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 859 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure859
