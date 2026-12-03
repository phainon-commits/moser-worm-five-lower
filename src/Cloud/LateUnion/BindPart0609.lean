import Cloud.LateUnion.RemainderData
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
open CloudLate
private theorem chunk1 (tail : Prop) (ht : tail) :
    Reaches Part0609.hole1 ∧ tail :=
  ⟨FifthStrict.CloudLate.LateTail.P0609Hole0001.reaches,ht⟩
theorem fill0609 : Part0609.Holes :=
  (chunk1 _ True.intro)
end FifthStrict.CloudLateUnion
