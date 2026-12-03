import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure711
def root : Box := [(0,75458536021636699),(226375608064910089,339563412097365133),(169781706048682566,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,5,0,2,3,1,5,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,2,1,5,0],.fan [1,72057594037927936,5,0,2,1,5,6,0],.fan [3,6181764704472064,4,6,2,1,5,0,53231263037379072,5,0,2,1,8,5,0,12644566296076800,4,0,2,1,4,0]],[9,10,10,10,3,4,4,11,0,12,12,12,13,11,12,0,1,12,1,12,11,12,0,11,12,14,1,0,1,1,1,12,6,4,12,6,4,12,6,4,0]⟩
theorem located : AngleRoots.atRoot 711 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 711 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure711
