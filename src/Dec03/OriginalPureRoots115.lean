import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure981
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,4,0,2,1,8,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,0,2,3,1,8,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,6,0,12,9,1,4,8,0],.fan [1,72057594037927936,5,5,2,1,4,8,0],.fan [1,72057594037927936,4,0,12,1,8,0],.fan [2,32385234414961408,5,0,2,1,4,8,0,39672359622966528,5,0,2,12,1,8,0],.fan [1,72057594037927936,4,0,2,9,4,0],.fan [1,72057594037927936,5,0,2,1,4,8,0],.fan [1,72057594037927936,4,0,3,4,8,0],.fan [1,72057594037927936,5,0,2,12,1,8,0],.corner [2,36274893459509248,5,0,2,1,4,8,0,35782700578418688,5,0,2,12,1,8,0] [10,0,12,0,6,0,0],.corner [1,72057594037927936,4,3,4,8,0,0] [1,0,0],.fan [2,42824972285222656,6,8,0,2,12,1,7,2,1,4,1,1,2,1,0,0,29232621752705280,5,0,2,1,4,8,0],.fan [1,72057594037927936,5,5,3,4,8,0,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,10,11,12,13,13,0,9,14,15,16,17,18,7,2,19,3,20,3,5,8,1,15,16,19,21,22,4,19,3,5,8,19,3,18,7,5,23,3,15,16,16,24,19,3,2,8,18,7,5,25,3,1,1,10,19,25,3,19,25,3,1,1,0,6,4,2,10,6,4,10,6,4,1,26,0,10,0]⟩
theorem located : AngleRoots.atRoot 981 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 981 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure981
