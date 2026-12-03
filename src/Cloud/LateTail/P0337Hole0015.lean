import Cloud.Late.Part0337Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0337Hole0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0337.hole15 :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,2,8,1,11,4,6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done) Part0337.hole15 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0337Hole0015
