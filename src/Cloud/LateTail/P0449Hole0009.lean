import Cloud.Late.Part0449Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0449Hole0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0449.hole9 :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,12,1,5,6,10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done) Part0449.hole9 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0449Hole0009
