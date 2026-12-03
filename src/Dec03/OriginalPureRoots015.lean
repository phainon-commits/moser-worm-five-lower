import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure73
def root : Box := [(0,75458536021636699),(56593902016227522,113187804032455044),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [2,45431828851951360,5,2,5,1,4,0,0,26625765185976576,7,8,5,3,1,4,7,0,2,1,4,1,1,3,1,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,5,1,3,4,0,0]],[9,9,9,9,9,10,0,11,10,0,1,1,12,2,6,9,4,6,9,4,6,9,4,10,13,13,3,13,4,14,4,0,0]⟩
theorem located : AngleRoots.atRoot 73 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 73 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure73
namespace FifthStrict.OriginalPure328
def root : Box := [(0,75458536021636699),(113187804032455044,169781706048682566),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0],.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,5,0,8,5,1,4,0],.fan [3,36412881052878336,5,8,5,1,4,0,0,27744900603025152,4,8,1,4,0,0,7899812382024448,5,8,1,4,7,0,0],.fan [2,34172213108293120,4,5,1,4,0,0,37885380929634816,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,5,1,3,4,0,0]],[9,10,9,10,1,11,12,1,6,13,4,14,2,10,1,6,10,4,6,9,4,15,0,15,16,16,3,16,4,17,4,0,0]⟩
theorem located : AngleRoots.atRoot 328 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 328 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure328
