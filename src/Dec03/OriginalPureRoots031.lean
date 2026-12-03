import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure199
def root : Box := [(0,75458536021636699),(0,113187804032455044),(169781706048682566,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,5,0,2,3,1,7,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,2,1,7,0],.fan [2,23919474299047424,4,0,2,1,8,0,48138119738880512,5,0,2,1,7,8,0],.fan [4,24387657502962688,4,0,2,1,7,0,21173874877904128,5,0,2,1,6,7,0,21418073640022784,5,0,2,1,3,4,0,5077988017038336,5,0,8,2,1,7,0]],[9,10,10,10,3,4,4,9,10,10,10,3,4,4,1,11,0,11,12,12,12,13,12,1,12,6,12,12,14,1,1,12,6,1,4,12,6,4,12,6,4,0,0]⟩
theorem located : AngleRoots.atRoot 199 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 199 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure199
