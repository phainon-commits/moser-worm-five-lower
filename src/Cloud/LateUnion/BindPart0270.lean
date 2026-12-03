import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0270.hole1 ∧ Reaches Part0270.hole2 ∧ Reaches Part0270.hole3 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0270Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0270Hole0002.reaches,FifthStrict.CloudLate.LateTail.P0270Hole0003.reaches,ht⟩
theorem fill0270 : Part0270.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
