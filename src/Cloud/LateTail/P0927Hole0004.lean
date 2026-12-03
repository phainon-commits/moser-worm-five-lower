import Cloud.Late.Part0927Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0927Hole0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0927.hole4 :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,6,12,1,7,4,8,11]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done) Part0927.hole4 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0927Hole0004
