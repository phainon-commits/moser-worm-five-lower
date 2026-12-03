import Cloud.Late.Part0992Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0992Hole0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0992.hole12 :=
  geometry (.corner [⟨⟨72057594037927936,[11,0,6,2,9,7,1,8,10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done) Part0992.hole12 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0992Hole0012
