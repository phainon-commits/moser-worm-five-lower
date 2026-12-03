import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure1019
def root : Box := [(0,75458536021636699),(396157314113592655,452751216129820178),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,6,1,8,0],.fan [4,23160410263997184,5,0,5,6,1,4,0,10637959712207360,4,0,2,1,4,0,1930757194534656,5,0,2,6,7,4,0,36328466867188736,4,0,6,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,6,0,5,6,1,3,4,2,0,3,1,1,5,1,0,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,4,0,6,1,10,0]],[9,10,1,11,0,11,9,12,13,14,15,3,13,4,16,8,6,2,1,0,0]⟩
theorem located : AngleRoots.atRoot 1019 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 1019 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure1019
namespace FifthStrict.OriginalPure357
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.cheap,.fan [1,72057594037927936,5,2,3,5,6,0,0],.fan [2,40559603755543808,5,9,10,1,6,0,0,31497990282384128,5,9,1,5,6,0,0],.fan [1,72057594037927936,5,2,3,1,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,2,1,6,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,5,2,1,5,6,0,0]],[9,10,11,5,12,13,14,3,8,4,15,2,16,6,1,17,0,17,9,18,1,0,0]⟩
theorem located : AngleRoots.atRoot 357 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 357 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure357
namespace FifthStrict.OriginalPure453
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,4,0,2,1,6,0],.fan [3,12175276349097728,5,11,3,1,4,10,0,52548524902057728,5,11,2,3,1,4,0,7333792786772480,5,11,12,3,1,4,0],.corner [1,72057594037927936,5,7,2,1,4,6,0] [5,0,0],.fan [1,72057594037927936,6,4,6,7,8,2,3,2,0,4,1,1,6,1,0,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [3,2420070426097152,5,7,2,1,3,6,0,43049364617000960,4,0,2,1,6,0,26588158994829824,5,0,2,1,5,6,0]],[9,10,11,12,13,14,3,15,16,3,5,7,4,2,1,17,0,17,9,18,1,0,0]⟩
theorem located : AngleRoots.atRoot 453 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 453 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure453
