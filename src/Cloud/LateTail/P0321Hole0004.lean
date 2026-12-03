import Cloud.Late.Part0321Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0321Hole0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0321.hole4 :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,2,10,1,3,6]⟩,.terminal⟩] .done) Part0321.hole4 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0321Hole0004
