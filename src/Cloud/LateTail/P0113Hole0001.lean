import Cloud.Late.Part0113Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0113Hole0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0113.hole1 :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,5,10,3,1,4,12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done) Part0113.hole1 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0113Hole0001
