import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure327
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(0,113187804032455044),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(-43515148693940453,0),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,2,1,6,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,3,1,6,0],.fan [2,41551857608984832,5,9,2,3,4,12,0,30505736428943104,5,9,3,11,6,12,0],.corner [2,28636018327243776,5,9,2,3,11,6,0,43421575710684160,5,0,9,3,11,6,0] [12,0,0],.fan [1,72057594037927936,5,9,2,3,11,6,0],.fan [1,72057594037927936,4,9,3,11,6,0],.fan [1,72057594037927936,4,0,3,11,12,0],.fan [1,72057594037927936,4,0,9,1,11,0],.fan [1,72057594037927936,4,0,9,1,10,0],.fan [1,72057594037927936,4,0,2,1,4,0],.corner [4,36338961187539968,4,0,2,1,6,0,22340706617782528,5,0,2,1,5,6,0,11689897697452544,4,0,2,1,4,0,1688028535152896,4,7,2,1,6,0] [6,0,0]],[9,10,11,12,3,13,6,11,14,14,14,14,15,16,8,17,6,18,8,14,3,5,7,4,14,6,14,3,7,3,19,2,2,4,20,2,1,21,0,21,9,22,1,0,0]⟩
theorem located : AngleRoots.atRoot 327 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 327 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure327
