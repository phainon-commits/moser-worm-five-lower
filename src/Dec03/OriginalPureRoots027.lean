import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure469
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [3,37372049929809920,4,0,2,1,6,0,28760243943481856,5,0,2,1,5,6,0,5925300164636160,5,7,0,2,1,6,0],.fan [1,72057594037927936,5,2,3,1,6,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,7,2,1,4,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [3,45334426278316800,4,0,2,1,6,0,8189670214435328,5,7,0,2,1,6,0,18533497545175808,5,0,2,1,5,6,0],.fan [3,37372049929809664,4,0,2,1,6,0,28760243943482112,5,0,2,1,5,6,0,5925300164636160,5,7,0,2,1,6,0]],[9,10,11,12,13,14,15,3,5,2,4,10,6,4,10,6,1,16,0,17,17,17,12,16,9,18,1,0,2,4,17,6,4,17,6,4,17,6,0]⟩
theorem located : AngleRoots.atRoot 469 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 469 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure469
