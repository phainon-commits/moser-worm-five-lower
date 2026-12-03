import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure871
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,0,2,3,1,7,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [4,40250302219146496,5,9,6,7,8,12,0,29468737945378816,4,9,6,7,12,0,2009694530212608,4,2,7,11,12,0,328859343190016,4,2,6,11,12,0],.fan [1,72057594037927936,4,0,6,7,8,0],.fan [3,43345025029183232,5,0,2,6,7,4,0,17449670532977408,4,0,6,7,8,0,11262898475767296,5,0,2,6,7,8,0],.fan [1,72057594037927936,4,2,3,4,12,0],.fan [1,72057594037927936,5,0,2,3,7,8,0],.fan [1,72057594037927936,5,0,2,3,11,12,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,8,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,12,3,13,14,15,1,14,5,7,16,17,17,17,17,17,5,17,0,17,6,4,18,8,17,3,17,5,17,6,4,17,6,4,7,3,5,4,19,2,20,6,1,21,0,20,0]⟩
theorem located : AngleRoots.atRoot 871 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 871 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure871
