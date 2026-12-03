import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure596
def root : Box := [(0,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [2,65953878891080960,5,0,7,3,5,6,0,6103715146846976,5,0,7,2,3,5,0],.fan [2,37320500006556928,5,0,7,3,5,6,0,34737094031371008,5,0,7,3,4,6,0],.fan [2,55602111500194560,5,0,7,3,4,6,0,16455482537733376,4,0,2,3,5,0],.fan [1,72057594037927936,4,6,7,3,5,0],.fan [2,8711908995141888,6,2,3,1,4,5,0,2,0,4,1,1,3,1,0,0,63345685042786048,6,6,0,7,3,4,5,2,2,5,1,1,3,1,0,0],.fan [1,72057594037927936,4,0,7,1,5,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,3,1,5,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,3,1,0,2,0],.fan [1,72057594037927936,5,0,2,1,5,6,0],.fan [1,72057594037927936,4,0,2,1,5,0],.fan [1,72057594037927936,5,0,2,3,5,6,0],.fan [1,72057594037927936,3,0,1,5,0]],[9,10,11,11,11,12,0,5,11,3,11,3,5,4,13,14,5,15,1,1,3,16,2,17,6,18,0,18,19,20,21,1,16,2,22,23,6,23,6,6,4,0,0]⟩
theorem located : AngleRoots.atRoot 596 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 596 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure596
