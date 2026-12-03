import Cloud.Late.Part0337Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0337Hole0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0337.hole14 :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,1,11,3,6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done) Part0337.hole14 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0337Hole0014
