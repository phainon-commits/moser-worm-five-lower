import Cloud.Late.Part0768Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0768Hole0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0768.hole29 :=
  geometry (.corner [⟨⟨37304880578847232,[6,2,7,1,8,5,4,0]⟩,.terminal⟩,⟨⟨24383727912238848,[0,6,2,7,1,4]⟩,.terminal⟩,⟨⟨10368985546841856,[0,9,6,2,1,8,5,12]⟩,.terminal⟩] .done) Part0768.hole29 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0768Hole0029
