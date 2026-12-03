import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure104
def root : Box := [(0,75458536021636699),(0,56593902016227522),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0],.fan [1,72057594037927936,5,5,6,1,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [2,42549727405473536,4,5,3,4,0,0,29507866632454400,5,5,6,3,4,0,0],.fan [3,40445570008144896,5,5,6,3,4,0,0,30046215221880064,4,5,3,4,0,0,1565808807902976,4,5,6,4,0,0],.corner [3,43373971158177792,5,5,6,3,4,0,0,27811927484996352,4,5,3,4,0,0,871695394753792,4,5,6,4,0,0] [1,0,0],.fan [3,43373971158177792,5,5,6,3,4,0,0,27811927484996352,4,5,3,4,0,0,871695394753792,4,5,6,4,0,0],.fan [3,44624060427391232,4,5,3,4,0,0,26789112415324416,5,5,6,3,4,0,0,644421195212288,4,5,6,4,0,0],.fan [2,47439470412213760,4,5,3,4,0,0,24618123625714176,4,6,3,4,0,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,5,1,3,4,0,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,2,6,3,4,0,0]],[9,9,9,10,9,1,6,9,4,11,2,6,9,4,12,13,14,15,1,6,16,4,12,3,11,2,6,17,4,3,6,18,4,19,0,19,10,20,21,21,3,11,2,22,22,3,11,2,5,6,20,4,20,4,6,0,0]⟩
theorem located : AngleRoots.atRoot 104 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 104 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure104
