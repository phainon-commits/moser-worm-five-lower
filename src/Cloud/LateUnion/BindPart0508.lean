import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0508.hole1 ∧ Reaches Part0508.hole2 ∧ Reaches Part0508.hole3 ∧ Reaches Part0508.hole4 ∧ Reaches Part0508.hole5 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0508Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0508Hole0002.reaches,FifthStrict.CloudLate.LateTail.P0508Hole0003.reaches,FifthStrict.CloudLate.LateTail.P0508Hole0004.reaches,FifthStrict.CloudLate.LateTail.P0508Hole0005.reaches,ht⟩
theorem fill0508 : Part0508.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
