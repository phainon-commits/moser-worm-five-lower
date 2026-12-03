import Cloud.Late.Part0409Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0409
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 409 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 409) := by
  rw [exactRows]
  exact goodNil
end Part0409
end FifthStrict.CloudLate
