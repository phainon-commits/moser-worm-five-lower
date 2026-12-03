import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0737.hole1 ∧ Reaches Part0737.hole2 ∧ Reaches Part0737.hole3 ∧ Reaches Part0737.hole4 ∧ Reaches Part0737.hole5 ∧ Reaches Part0737.hole6 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0737Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0737Hole0002.reaches,FifthStrict.CloudLate.LateTail.P0737Hole0003.reaches,FifthStrict.CloudLate.LateTail.P0737Hole0004.reaches,FifthStrict.CloudLate.LateTail.P0737Hole0005.reaches,FifthStrict.CloudLate.LateTail.P0737Hole0006.reaches,ht⟩
theorem fill0737 : Part0737.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
