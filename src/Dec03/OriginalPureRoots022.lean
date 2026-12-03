import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure299
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,3,1,0,8,0],.fan [1,72057594037927936,5,7,8,5,1,4,0],.fan [2,30637608447969280,4,0,8,1,11,0,41419985589958656,5,9,7,8,1,12,0],.fan [1,72057594037927936,5,0,8,5,3,4,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [3,35380442366670080,5,9,8,1,6,12,0,30139065093074688,5,9,8,1,5,12,0,6538086578183168,5,9,8,1,11,0,0],.fan [3,16233492675692800,5,4,2,8,1,3,0,33536618509181696,5,4,2,8,1,5,0,22287482853053440,5,4,2,8,1,6,0],.fan [2,30356087844357888,5,0,2,8,1,4,0,41701506193570048,6,8,1,6,4,0,2,2,1,4,1,1,6,1,0,0],.fan [2,18057254976339200,5,0,2,8,1,4,0,54000339061588736,5,2,1,3,4,0,0],.fan [1,72057594037927936,5,0,2,8,5,4,0]],[9,10,11,12,12,12,12,13,14,15,5,3,1,16,2,1,6,6,17,18,9,19,20,3,6,9,4,3,7,21,5,16,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 299 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 299 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure299
