import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure873
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [4,35226336263138816,4,6,1,4,0,0,22599693644027392,5,5,6,1,4,0,0,2029782453903360,4,6,7,4,0,0,12201781676858368,4,0,2,1,4,0],.fan [1,72057594037927936,4,6,3,4,0,0],.fan [3,20321368067970304,5,6,3,7,4,0,0,16754435079248384,4,6,3,4,0,0,34981790890709248,5,5,6,3,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,9,6,1,8,0],.fan [1,72057594037927936,4,6,1,4,0,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0]],[9,10,11,11,12,11,4,11,3,6,13,2,11,4,6,3,14,4,1,15,0,15,9,16,17,18,19,3,6,7,11,11,11,5,11,3,6,14,4,4,13,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 873 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 873 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure873
