import Cloud.Late.Part0337Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0337Hole0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0337.hole3 :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,10,1,4,12]⟩,(.rotate 1 .terminal)⟩] .done) Part0337.hole3 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0337Hole0003
