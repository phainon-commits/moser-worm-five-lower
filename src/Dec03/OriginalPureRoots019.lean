import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure505
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,0,12,1,3,4,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,5,0,8,1,3,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,9,3,4,0],.fan [1,72057594037927936,6,3,4,0,2,12,9,2,0,2,1,1,4,1,0,0],.fan [2,67408576393319936,5,0,2,9,3,4,0,4649017644608000,4,0,12,1,10,0]],[9,10,11,12,9,13,14,14,14,3,15,16,3,6,14,4,6,14,4,17,16,3,18,4,7,2,6,8,9,4,19,7,1,0,0]⟩
theorem located : AngleRoots.atRoot 505 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 505 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure505
