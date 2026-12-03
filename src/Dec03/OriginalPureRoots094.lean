import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure603
def root : Box := [(0,75458536021636699),(282969510081137611,339563412097365133),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,7,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.corner [1,72057594037927936,5,0,6,7,1,4,0] [6,0,5,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,7,1,5,0],.fan [1,72057594037927936,5,0,7,1,3,4,0],.fan [1,72057594037927936,4,7,3,5,0,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [3,33647994228406528,5,6,2,1,4,5,0,27686265675906048,4,6,7,1,5,0,10723334133615360,5,6,7,2,1,4,0],.fan [1,72057594037927936,5,0,6,7,1,4,0],.fan [3,15999464164893184,7,5,0,6,7,2,1,3,2,1,5,1,1,6,1,0,0,56054185837420800,5,0,2,1,3,4,0,3944035613952,6,1,3,4,0,6,2,2,0,3,1,1,3,1,0,0],.fan [1,72057594037927936,4,0,7,11,5,0],.fan [1,72057594037927936,5,6,7,1,4,0,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,2,11,4,0,0]],[9,9,9,9,10,0,9,11,1,10,0,1,12,2,6,9,4,6,9,4,6,9,4,10,9,13,13,9,14,15,3,16,15,3,6,6,12,2,1,1,17,18,19,16,16,3,16,4,20,7,5,6,12,2,5,21,22,22,3,22,4,23,7,12,2,6,1,1,6,9,4,0,0]⟩
theorem located : AngleRoots.atRoot 603 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 603 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure603
