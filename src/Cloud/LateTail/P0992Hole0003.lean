import Cloud.Late.Part0992Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0992Hole0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0992.hole3 :=
  geometry (.corner [⟨⟨72057594037927936,[11,6,12,2,3,8,10,0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done) Part0992.hole3 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0992Hole0003
