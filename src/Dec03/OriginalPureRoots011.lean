import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure491
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,8,1,10,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,8,1,3,4,0],.fan [2,57913451633041920,4,11,8,5,10,0,14144142404886016,5,11,0,8,5,10,0],.fan [3,7773325391300352,5,0,2,8,5,4,0,47156123502980352,5,0,2,8,3,4,0,17128145143647232,4,0,8,1,6,0]],[9,10,11,12,13,14,15,3,16,4,17,17,8,17,17,8,3,18,15,3,7,5,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 491 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 491 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure491
namespace FifthStrict.OriginalPure887
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,4,0,2,1,8,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,5,0,2,1,7,8,0],.fan [1,72057594037927936,4,0,2,3,11,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,6,11,8,0],.fan [1,72057594037927936,5,0,2,3,11,4,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,11,0,12,6,4,13,13,3,13,2,14,2,15,14,2,16,8,4,7,1,17,0,10,0]⟩
theorem located : AngleRoots.atRoot 887 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 887 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure887
