import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure1013
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,5,0,2,3,1,8,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,2,9,4,0],.fan [1,72057594037927936,4,0,2,1,8,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,12,13,3,4,14,7,2,15,6,1,16,0,15,0]⟩
theorem located : AngleRoots.atRoot 1013 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 1013 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure1013
namespace FifthStrict.OriginalPure361
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [2,69673127639932160,4,8,3,4,0,0,2384466397995776,5,8,5,3,4,0,0],.fan [2,65861596460874752,4,8,3,4,0,0,6195997577053184,5,8,5,3,4,0,0]],[9,10,11,9,12,13,3,9,4,14,14,3,15,4,4,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 361 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 361 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure361
namespace FifthStrict.OriginalPure471
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,4,0,2,3,1,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,3,1,6,0],.fan [1,72057594037927936,4,0,2,1,4,0],.corner [4,38026989722693120,4,0,2,1,6,0,20652678082629376,5,0,2,1,5,6,0,11689897697452544,4,0,2,1,4,0,1688028535152896,5,7,2,1,5,6,0] [6,0,0]],[9,10,11,12,13,3,4,14,6,2,1,15,0,15,9,16,1,0,0]⟩
theorem located : AngleRoots.atRoot 471 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 471 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure471
