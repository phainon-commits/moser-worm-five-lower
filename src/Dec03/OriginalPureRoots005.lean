import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure473
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,8,3,6,0,0],.fan [2,69477043018945792,5,7,8,3,6,0,0,2580551018982144,5,8,3,4,6,0,0],.corner [2,68873926681721344,5,7,8,3,6,0,0,3183667356206592,5,8,3,4,6,0,0] [6,0,2,1,0,0,0]],[9,10,11,9,12,13,14,15,16,5,1,2,14,4,14,3,3,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 473 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 473 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure473
namespace FifthStrict.OriginalPure487
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.cheap,.fan [1,72057594037927936,5,0,2,3,5,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,1,5,6,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,12,5,13,14,3,4,15,6,2,1,16,0,16,9,15,1,0,0]⟩
theorem located : AngleRoots.atRoot 487 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 487 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure487
namespace FifthStrict.OriginalPure843
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,0,5,6,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,5,6,1,0,0],.fan [3,49214320645547264,4,9,2,1,4,0,18250056465188096,5,9,2,1,3,12,0,4593216927192576,4,9,1,11,12,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,6,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,1,11,0,11,9,12,13,14,15,3,7,16,4,6,17,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 843 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 843 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure843
