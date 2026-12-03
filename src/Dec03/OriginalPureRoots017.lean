import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure501
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,0,2,3,1,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,6,0,12,9,1,5,6,0],.fan [1,72057594037927936,5,0,2,3,5,6,0],.fan [1,72057594037927936,5,0,8,3,5,6,0],.fan [2,60057444706722560,5,0,2,3,5,6,0,12000149331205376,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,6,0],.fan [1,72057594037927936,4,0,2,9,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,5,6,0]],[9,10,11,12,13,14,14,5,15,15,1,4,16,14,5,6,8,3,4,17,6,18,7,2,1,19,0,19,9,20,1,0,0]⟩
theorem located : AngleRoots.atRoot 501 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 501 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure501
namespace FifthStrict.OriginalPure585
def root : Box := [(0,75458536021636699),(282969510081137611,339563412097365133),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,7,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.corner [3,17628088859633664,7,6,7,3,1,4,5,0,2,1,4,1,1,3,1,0,0,23028121529931264,4,0,2,1,4,0,31401383648363008,5,2,7,1,4,0,0] [5,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,7,1,3,4,0,0]],[9,9,9,9,10,0,9,11,1,10,0,1,12,2,6,9,4,6,9,4,6,9,4,10,13,13,3,13,4,14,4,0,0]⟩
theorem located : AngleRoots.atRoot 585 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 585 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure585
