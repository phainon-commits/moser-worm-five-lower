import Cloud.Late.Part0159Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0159Hole0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0159.hole12 :=
  geometry (.corner [⟨⟨72057594037927936,[12,1,10,11,0]⟩,.terminal⟩] .done) Part0159.hole12 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0159Hole0012
