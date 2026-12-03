import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0927.hole1 ∧ Reaches Part0927.hole2 ∧ Reaches Part0927.hole3 ∧ Reaches Part0927.hole4 ∧ Reaches Part0927.hole5 ∧ Reaches Part0927.hole6 ∧ Reaches Part0927.hole7 ∧ Reaches Part0927.hole8 ∧ Reaches Part0927.hole9 ∧ Reaches Part0927.hole10 ∧ Reaches Part0927.hole11 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0927Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0002.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0003.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0004.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0005.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0006.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0007.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0008.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0009.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0010.reaches,FifthStrict.CloudLate.LateTail.P0927Hole0011.reaches,ht⟩
theorem fill0927 : Part0927.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
