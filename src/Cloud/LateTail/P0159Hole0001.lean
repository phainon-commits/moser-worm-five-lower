import Cloud.Late.Part0159Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0159Hole0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0159.hole1 :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,5,12,1,6,4,7,11,8]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done) Part0159.hole1 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0159Hole0001
