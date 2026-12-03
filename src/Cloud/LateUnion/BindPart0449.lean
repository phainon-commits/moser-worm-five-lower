import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0449.hole1 ∧ Reaches Part0449.hole2 ∧ Reaches Part0449.hole3 ∧ Reaches Part0449.hole4 ∧ Reaches Part0449.hole5 ∧ Reaches Part0449.hole6 ∧ Reaches Part0449.hole7 ∧ Reaches Part0449.hole8 ∧ Reaches Part0449.hole9 ∧ Reaches Part0449.hole10 ∧ Reaches Part0449.hole11 ∧ Reaches Part0449.hole12 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0449Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0002.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0003.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0004.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0005.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0006.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0007.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0008.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0009.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0010.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0011.reaches,FifthStrict.CloudLate.LateTail.P0449Hole0012.reaches,ht⟩
theorem fill0449 : Part0449.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
