import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure303
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [3,39089531224660992,5,9,8,1,5,12,0,3187140584091136,5,9,8,1,5,6,0,29780922229175808,5,9,8,1,6,12,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [2,60432627657130496,5,2,8,1,5,4,0,11624966380797440,4,2,1,5,4,0],.fan [1,72057594037927936,5,0,8,1,5,6,0],.fan [1,72057594037927936,5,0,2,8,1,4,0],.fan [3,41083949446108672,4,0,8,5,6,0,27445491153370368,5,0,2,8,5,4,0,3528153438448896,5,0,2,8,5,6,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,4,2,8,1,5,0],.fan [3,33223390862995200,5,0,8,1,5,6,0,17638496907287296,5,0,8,1,5,4,0,21195706267645440,6,6,0,2,8,1,5,2,1,5,1,1,2,1,0,0],.fan [1,72057594037927936,6,4,0,2,8,1,5,2,0,2,1,1,0,1,0,0],.fan [1,72057594037927936,4,0,1,5,6,0],.fan [1,72057594037927936,5,4,0,2,8,5,0],.fan [2,54432900759851520,5,0,8,1,5,6,0,17624693278076416,4,4,0,8,1,0]],[9,10,11,2,12,13,14,13,6,1,13,6,13,6,15,5,11,2,3,16,4,7,1,17,0,17,9,10,11,2,18,19,20,5,3,11,2,21,6,22,5,23,4,7,1,0,0]⟩
theorem located : AngleRoots.atRoot 303 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 303 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure303
