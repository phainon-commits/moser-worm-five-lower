import Cloud.Late.Part0449Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail.P0449Hole0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Exact four-worm area rule applied to the complete original hole. -/
theorem reaches : Reaches Part0449.hole6 :=
  geometry (.corner [⟨⟨10447459417164544,[0,7,8,1,5,6]⟩,.terminal⟩,⟨⟨43117420280397056,[0,7,8,1,6]⟩,.terminal⟩,⟨⟨10920672569051904,[0,2,8,1,5,6,10]⟩,.terminal⟩,⟨⟨7572041771314432,[0,2,8,12,1,6,10]⟩,.terminal⟩] .done) Part0449.hole6 (by decide +kernel)
#print axioms reaches
end FifthStrict.CloudLate.LateTail.P0449Hole0006
