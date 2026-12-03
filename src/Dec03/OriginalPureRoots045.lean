import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure297
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,2,8,1,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,8,1,3,4,0,0],.fan [3,9660093037889024,5,8,1,5,4,0,0,51198963736775168,6,3,4,0,2,8,1,2,2,5,1,1,2,1,0,0,11198537263263744,5,8,1,5,6,0,0],.fan [1,72057594037927936,5,0,8,1,3,4,0],.fan [4,20206348622790144,4,9,8,5,12,0,1793849598282752,5,9,8,5,4,12,0,3602654565319680,5,9,8,5,3,4,0,46454741251535360,4,9,8,5,6,0],.fan [1,72057594037927936,5,4,2,8,5,3,0],.fan [1,72057594037927936,4,8,5,4,0,0],.fan [2,54096036022923520,5,8,5,6,4,0,0,17961558015004416,4,8,5,4,0,0],.fan [1,72057594037927936,5,2,8,5,3,4,0]],[9,10,11,9,12,12,3,13,2,14,15,14,4,6,14,4,13,2,3,16,4,17,13,2,18,19,19,4,19,20,19,4,6,19,4,0,3,21,5,13,2,7,19,4,5,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 297 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 297 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure297
