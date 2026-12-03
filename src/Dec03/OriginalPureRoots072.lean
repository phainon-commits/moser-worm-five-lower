import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure301
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,8,1,5,4,2,0],.fan [2,54432900759851520,5,8,1,5,6,0,0,17624693278076416,4,8,1,4,0,0],.fan [2,54140802144256512,5,8,1,5,6,0,0,17916791893671424,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,1,5,6,0,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [2,31817317617248512,5,12,8,1,5,6,0,40240276420679424,5,12,9,8,1,6,0],.fan [1,72057594037927936,5,0,8,1,5,6,0],.fan [1,72057594037927936,5,4,2,8,1,5,0],.fan [1,72057594037927936,5,9,10,1,6,0,0],.fan [1,72057594037927936,5,8,1,5,6,0,0],.corner [1,72057594037927936,5,8,1,5,6,0,0] [6,8,0,0,0],.fan [1,72057594037927936,5,2,8,5,4,0,0],.fan [1,72057594037927936,6,5,4,0,9,8,1,2,0,3,1,1,4,1,0,0],.fan [1,72057594037927936,6,8,1,5,4,0,9,0],.fan [1,72057594037927936,4,1,3,4,0,0],.fan [2,65807659630388736,5,4,12,2,8,5,0,6249934407539200,5,0,12,9,8,5,0]],[9,10,11,12,12,1,11,4,13,2,1,3,14,6,15,4,1,16,0,16,9,17,13,2,9,18,1,19,20,21,21,22,22,5,23,5,1,21,24,25,5,1,2,21,6,1,21,6,21,6,8,26,4,3,13,2,27,5,1,7,14,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 301 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 301 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure301
