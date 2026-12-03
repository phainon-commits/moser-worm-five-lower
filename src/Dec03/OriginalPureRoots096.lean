import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure105
def root : Box := [(0,75458536021636699),(56593902016227522,113187804032455044),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0],.fan [1,72057594037927936,5,8,5,1,4,0,0],.fan [1,72057594037927936,4,5,6,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,5,3,4,0,0],.fan [2,57440350063584512,4,5,3,4,0,0,14617243974343424,5,5,3,6,4,0,0],.fan [1,72057594037927936,4,9,5,4,0,0],.fan [3,5275808924707072,6,6,4,7,12,9,5,0,39154448348654592,6,4,12,9,2,5,6,0,27627336764566272,5,9,3,6,4,12,0],.fan [1,72057594037927936,5,9,5,6,4,0,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,5,5,1,3,4,0,0],.fan [2,67852331055627776,4,5,3,4,0,0,4205262982300160,5,5,6,3,4,0,0]],[9,9,9,9,9,9,10,11,5,10,11,5,0,1,1,1,6,9,4,12,2,6,9,4,13,13,13,14,14,14,15,16,17,2,8,5,1,1,14,3,1,6,13,4,13,3,12,2,6,13,4,3,6,18,4,19,0,19,9,20,21,3,22,4,23,23,5,13,3,18,4,4,6,0,0]⟩
theorem located : AngleRoots.atRoot 105 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 105 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure105
