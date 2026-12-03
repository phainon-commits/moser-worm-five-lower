import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure331
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,3,1,0,8,0],.fan [1,72057594037927936,4,7,8,1,6,0],.fan [2,35294170483852544,5,9,7,8,1,12,0,36763423554075392,4,8,1,11,0,0],.fan [1,72057594037927936,4,7,8,3,6,0],.fan [2,53576344643808768,5,7,8,2,3,4,0,18481249394119168,4,7,8,3,4,0],.fan [1,72057594037927936,4,7,8,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [3,49214320645547264,4,9,2,1,4,0,18250056465188096,5,9,2,1,3,12,0,4593216927192576,4,9,1,11,12,0],.fan [1,72057594037927936,5,2,1,3,4,0,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [2,35443401424249600,5,7,8,1,3,4,0,36614192613678336,4,7,8,3,4,0],.fan [1,72057594037927936,5,7,8,1,3,4,0],.fan [1,72057594037927936,4,7,1,3,4,0]],[9,10,11,12,12,12,12,13,14,5,15,16,5,3,1,17,4,18,2,1,6,6,19,20,21,3,7,22,23,23,1,23,24,23,5,1,3,6,4,18,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 331 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 331 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure331
