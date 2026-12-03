import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure367
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.corner [4,19989120152743168,5,0,2,3,1,4,0,8082173010512896,4,0,8,1,4,0,37148311743776768,5,0,8,1,5,6,0,6837989130895104,5,0,2,8,1,4,0] [8,0,0],.fan [1,72057594037927936,5,0,8,1,5,6,0],.fan [1,72057594037927936,4,0,8,1,4,0],.fan [2,56151101350214400,5,0,8,3,5,6,0,15906492687713536,4,0,8,3,4,0],.fan [4,10245137847851776,5,0,2,8,5,4,0,33223387152201728,5,0,2,3,5,4,0,14152533341971200,4,0,3,5,4,0,14436535695903232,5,0,8,3,5,4,0],.fan [1,72057594037927936,4,0,1,5,6,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [2,56763267994307072,5,9,2,1,3,4,0,15294326043620864,4,0,2,1,11,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0]],[9,10,11,6,12,11,6,4,13,3,14,5,15,6,16,2,17,4,1,18,0,18,9,19,20,21,3,16,2,7,1,0,0]⟩
theorem located : AngleRoots.atRoot 367 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 367 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure367
namespace FifthStrict.OriginalPure377
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,3,1,0,8,0],.fan [1,72057594037927936,5,0,7,8,3,4,0],.fan [1,72057594037927936,5,0,8,5,3,4,0],.fan [1,72057594037927936,4,0,8,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0]],[9,10,11,12,12,12,12,13,14,5,15,3,1,16,2,1,6,6,17,18,3,9,4,15,15,3,15,4,4,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 377 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 377 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure377
