import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure841
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,6,1,4,0,0],.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,5,6,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,6,1,3,4,0,0]],[9,9,9,10,11,12,0,1,13,2,6,9,4,6,9,4,6,9,4,12,10,14,14,3,14,4,15,4,1,0,0]⟩
theorem located : AngleRoots.atRoot 841 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 841 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure841
namespace FifthStrict.OriginalPure72
def root : Box := [(0,75458536021636699),(0,56593902016227522),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,5,1,4,0,0],.fan [1,72057594037927936,5,5,6,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,5,1,3,4,0,0]],[9,9,9,10,11,0,9,11,0,1,9,1,12,2,6,9,4,6,9,4,6,9,4,11,13,13,3,13,4,14,4,0,0]⟩
theorem located : AngleRoots.atRoot 72 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 72 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure72
