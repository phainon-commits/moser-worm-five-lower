import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure345
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,3,1,0,8,0],.fan [2,40836730911277824,5,0,7,8,3,4,0,31220863126650112,4,7,8,3,4,0],.fan [1,72057594037927936,4,7,8,3,4,0],.cheap,.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0]],[9,10,11,12,12,12,12,13,14,4,15,3,1,16,2,1,6,6,17,18,3,16,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 345 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 345 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure345
namespace FifthStrict.OriginalPure427
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [3,51576278606178304,4,0,8,1,10,0,12895319290016256,5,0,7,8,1,10,0,7585996141733376,4,0,7,8,5,0],.fan [2,45069155893794304,5,2,8,1,3,4,0,26988438144133632,5,2,8,1,5,4,0],.fan [1,72057594037927936,5,0,2,8,1,4,0],.fan [1,72057594037927936,5,0,8,1,3,4,0],.corner [1,72057594037927936,6,3,4,0,2,8,1,2,2,5,1,1,2,1,0,0] [5,0,0],.fan [3,29421058621736960,5,0,8,1,3,4,0,14038400826336000,4,0,8,1,4,0,28598134589854976,4,0,8,1,5,0]],[9,10,11,12,12,9,13,14,15,3,16,6,15,4,17,4,17,4,3,6,2,12,8,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 427 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 427 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure427
