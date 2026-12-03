import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0225.hole1 ∧ Reaches Part0225.hole2 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0225Hole0001.reaches,FifthStrict.CloudLate.LateTail.P0225Hole0002.reaches,ht⟩
theorem fill0225 : Part0225.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
