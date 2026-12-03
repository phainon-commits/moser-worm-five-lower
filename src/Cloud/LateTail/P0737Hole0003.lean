import Cloud.Late.Part0737Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0737Hole0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0737.hole3 :=
  geometry (.corner [⟨⟨72057594037927936,[11,0,6,12,9,3,5,10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done) Part0737.hole3 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0737Hole0003
