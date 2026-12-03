import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0481.hole1 ∧ Reaches Part0481.hole2 ∧ Reaches Part0481.hole3 ∧ Reaches Part0481.hole4 ∧ Reaches Part0481.hole5 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0481Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0481Hole0002.reaches,FifthStrict.CloudLate.LateTail.P0481Hole0003.reaches,FifthStrict.CloudLate.LateTail.P0481Hole0004.reaches,FifthStrict.CloudLate.LateTail.P0481Hole0005.reaches,ht⟩
theorem fill0481 : Part0481.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
