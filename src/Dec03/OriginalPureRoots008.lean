import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure584
def root : Box := [(0,75458536021636699),(226375608064910089,282969510081137611),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [2,36663800444416000,4,8,1,4,0,0,35393793593511936,4,0,7,1,5,0],.fan [1,72057594037927936,5,7,8,1,4,0,0],.fan [1,72057594037927936,4,0,7,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,8,1,3,4,0,0]],[9,10,11,12,1,6,10,4,6,9,4,13,0,13,14,14,3,14,4,15,4,0,0]⟩
theorem located : AngleRoots.atRoot 584 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 584 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure584
namespace FifthStrict.OriginalPure1017
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,6,1,4,0],.corner [3,44406141119790336,4,0,6,1,4,0,25167948723690240,5,0,5,6,1,4,0,2483504194447360,5,0,5,6,7,4,0] [6,0,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,1,3,4,0],.fan [2,3766531372214528,4,0,9,1,10,0,68291062665713408,5,0,2,9,3,4,0]],[9,10,11,12,6,2,13,4,1,14,0,14,9,15,15,0,16,4,17,7,1,0,0]⟩
theorem located : AngleRoots.atRoot 1017 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 1017 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure1017
