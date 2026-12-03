import Cloud.Late.Part0449Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0449Hole0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0449.hole3 :=
  geometry (.corner [⟨⟨72057594037927936,[11,2,1,4,10]⟩,.terminal⟩] .done) Part0449.hole3 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0449Hole0003
