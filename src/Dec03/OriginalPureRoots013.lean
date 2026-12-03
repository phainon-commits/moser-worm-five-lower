import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure421
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(-43515148693940453,0),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [5,38937165897906176,5,11,2,1,4,10,0,12921642427573504,5,11,8,1,5,10,0,5736142098192384,5,11,8,1,6,10,0,8854434336177920,5,11,12,1,6,10,0,5608209278077952,5,11,2,12,1,4,0],.fan [1,72057594037927936,5,2,1,5,6,0,0],.fan [2,9123541190747648,5,2,1,5,6,4,0,62934052847180288,5,2,8,1,6,4,0],.fan [4,22579293776417536,5,8,1,5,6,0,0,24739150130755584,5,2,1,5,4,0,0,3310573622429952,5,2,8,1,6,0,0,21428576508324864,5,2,8,1,4,0,0],.fan [3,42987423574323200,5,8,1,5,6,0,0,19289376925371136,5,2,8,1,4,0,0,9780793538233600,5,2,8,1,6,0,0],.fan [1,72057594037927936,4,12,1,6,0,0],.fan [1,72057594037927936,4,0,2,1,4,0]],[9,10,11,12,13,14,15,14,0,3,14,5,14,5,12,6,3,4,7,16,6,2,1,17,0,17,9,12,1,0,0]⟩
theorem located : AngleRoots.atRoot 421 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 421 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure421
namespace FifthStrict.OriginalPure617
def root : Box := [(0,75458536021636699),(282969510081137611,339563412097365133),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [2,36028797018963712,5,2,7,1,4,0,0,36028797018964224,5,7,3,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,7,1,4,0,0],.fan [1,72057594037927936,4,0,7,1,5,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,2,3,4,0,0],.fan [1,72057594037927936,4,9,2,1,4,0],.fan [1,72057594037927936,4,7,3,4,0,0],.fan [1,72057594037927936,3,0,1,4,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,0,10,11,12,12,13,14,3,1,1,15,13,14,3,7,16,16,5,16,3,17,4,4,1,6,18,2,0,0]⟩
theorem located : AngleRoots.atRoot 617 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 617 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure617
