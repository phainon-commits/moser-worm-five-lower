import Cloud.Late.Part0927Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0927Hole0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0927.hole6 :=
  geometry (.corner [⟨⟨72057594037927936,[0,6,12,1,8]⟩,.terminal⟩] .done) Part0927.hole6 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0927Hole0006
