import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure857
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,0,5,6,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,6,1,4,0],.fan [1,72057594037927936,5,9,10,1,4,0,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,5,5,6,3,8,0,0],.fan [3,29780922229175808,5,6,10,11,8,0,0,3187140584091136,5,5,6,11,8,0,0,39089531224660992,5,5,10,11,8,0,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,1,11,0,11,9,12,13,14,15,3,8,16,7,6,17,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 857 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 857 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure857
namespace FifthStrict.OriginalPure891
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [3,37372049929809664,4,0,6,1,4,0,28760243943482112,5,0,5,6,1,4,0,5925300164636160,5,0,6,7,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,6,1,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,2,11,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,1,11,0,11,9,12,13,14,3,12,4,6,15,7,16,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 891 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 891 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure891
namespace FifthStrict.OriginalPure971
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [1,72057594037927936,5,0,5,6,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [2,43441491788779264,5,11,2,1,3,10,0,28616102249148672,5,11,2,1,3,4,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,6,1,10,0],.fan [1,72057594037927936,5,0,6,1,3,4,0]],[9,10,1,11,0,11,9,12,13,14,15,3,16,8,7,17,4,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 971 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 971 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure971
