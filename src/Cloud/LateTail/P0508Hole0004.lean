import Cloud.Late.Part0508Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0508Hole0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0508.hole4 :=
  geometry (.corner [⟨⟨72057594037927936,[0,8,2,12,9,1,6,4,7]⟩,(.cut 3 7 true (.side 9 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done) Part0508.hole4 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0508Hole0004
