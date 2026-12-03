import Cloud.Late.Part0768Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0768Hole0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0768.hole17 :=
  geometry (.corner [⟨⟨72057594037927936,[0,6,2,7,1,4]⟩,.terminal⟩] .done) Part0768.hole17 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0768Hole0017
