import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure329
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,8,1,3,4,0,0]],[9,10,11,12,12,3,12,4,13,4,1,0,0]⟩
theorem located : AngleRoots.atRoot 329 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 329 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure329
namespace FifthStrict.OriginalPure967
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,0,2,3,1,10,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,2,1,8,0]],[9,10,11,11,11,3,4,4,1,12,0,13,0]⟩
theorem located : AngleRoots.atRoot 967 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 967 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure967
namespace FifthStrict.OriginalPure379
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,8,1,3,4,0],.fan [1,72057594037927936,5,0,2,10,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,11,9,12,13,3,14,4,15,7,16,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 379 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 379 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure379
namespace FifthStrict.OriginalPure837
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [3,37539323640834816,5,9,3,1,4,12,0,22992358925335296,5,2,3,1,4,12,0,11525911471757824,5,9,2,3,1,4,0],.fan [1,72057594037927936,4,2,1,8,0,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,5,2,3,4,8,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,3,1,8,0,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,12,13,3,4,7,14,2,15,6,1,16,0,11,0]⟩
theorem located : AngleRoots.atRoot 837 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 837 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure837
