import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure363
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.corner [1,72057594037927936,6,2,1,3,4,12,9,2,0,3,1,1,1,1,0,0] [2,0,0],.fan [1,72057594037927936,5,9,2,3,4,12,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.corner [3,41316412977545216,4,9,8,5,12,0,6115287304676352,5,9,8,5,11,12,0,24625893755706368,4,0,8,1,6,0] [9,0,0],.fan [3,41316412977545216,4,9,8,5,12,0,6115287304676352,5,9,8,5,11,12,0,24625893755706368,4,0,8,1,6,0],.fan [2,30419587578875392,6,9,8,1,3,4,12,0,41638006459052544,4,9,8,5,12,0],.fan [1,72057594037927936,4,9,8,5,12,0],.fan [1,72057594037927936,5,12,9,8,5,11,0],.fan [1,72057594037927936,5,9,8,5,3,4,0],.fan [2,61392626303286784,4,9,8,5,12,0,10664967734641152,5,9,8,5,11,12,0],.corner [3,35479539837575680,5,0,2,8,3,4,0,10197209996573696,5,0,2,8,5,4,0,26380844203778560,5,0,2,5,3,4,0] [2,0,0],.fan [1,72057594037927936,4,0,9,1,10,0]],[9,10,11,9,12,13,3,14,15,3,7,16,17,5,18,4,19,20,2,0,21,4,22,8,13,3,23,15,3,7,5,24,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 363 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 363 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure363
