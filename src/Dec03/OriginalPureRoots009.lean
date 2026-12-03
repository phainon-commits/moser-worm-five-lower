import Dec03.AngleRoots
open MoserWorm WormCoverage WormCoverage.GlobalData FifthStrict.DirectRoute
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.OriginalPure457
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,8,1,4,0,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [2,14022257490414080,4,0,12,1,10,0,58035336547513856,5,11,2,1,3,4,0],.fan [3,50205056709039616,5,11,2,3,4,10,0,14133477473107968,5,11,12,2,3,10,0,7719059855780352,4,0,12,1,10,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,8,3,6,0,0],.fan [2,69477043018945792,5,7,8,3,6,0,0,2580551018982144,5,8,3,4,6,0,0],.corner [2,68873926681721344,5,7,8,3,6,0,0,3183667356206592,5,8,3,4,6,0,0] [6,0,2,1,0,0,0]],[9,10,11,12,13,14,15,3,16,17,18,19,5,1,17,3,3,7,9,4,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 457 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 457 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure457
namespace FifthStrict.OriginalPure507
def root : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(0,34443529950129554),(0,43515148693940453),(-34443529950129554,0),(0,43515148693940453),(0,34443529950129554)]
def packet : IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,4,0],.fan [1,72057594037927936,4,0,2,1,4,0],.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,6,0,7,8,1,3,4,2,0,3,1,1,7,1,0,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [2,35973512218184192,5,0,2,9,3,10,0,36084081819743744,5,0,2,9,3,4,0],.fan [1,72057594037927936,4,0,8,9,10,0],.fan [1,72057594037927936,5,0,12,3,10,11,0],.fan [1,72057594037927936,5,0,2,1,3,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,8,1,3,4,0]],[9,10,11,12,13,13,13,14,15,8,2,16,3,2,17,18,3,19,4,2,2,6,1,0,0]⟩
theorem located : AngleRoots.atRoot 507 = some root := by decide +kernel
theorem checked : integerCheck EmptyLedger [] packet root = true := by decide +kernel
theorem strict (b : Box) (hit : AngleRoots.atRoot 507 = some b) (p : Placement) (g : ℂ ≃ᵢ ℂ)
    (inside : Endpoint.NativeInside p b) : U4 < normArea5 p g := by
  rw [located] at hit
  cases hit
  exact integer_strict packet root checked p g inside
#print axioms strict
end FifthStrict.OriginalPure507
