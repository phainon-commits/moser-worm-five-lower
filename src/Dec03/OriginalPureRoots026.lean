import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure459
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,3,1,0,8,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,7,8,1,10,0],.cheap,.fan [2,46899257010908160,5,11,2,1,3,10,0,25158337027019776,4,11,2,1,3,0],.corner [1,72057594037927936,5,11,2,1,3,10,0] [10,0,0],.fan [2,26618558985981952,4,11,2,3,4,0,45439035051945984,5,11,2,1,3,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0]],[9,10,11,12,12,12,13,12,14,14,14,5,5,15,3,1,2,1,6,6,13,16,17,7,16,8,18,3,19,20,3,7,9,4,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 459 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 459 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure459
