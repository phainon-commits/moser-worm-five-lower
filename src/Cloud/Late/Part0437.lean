import Cloud.Late.Part0437Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0437
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 437 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 437) := by
  rw [exactRows]
  exact goodNil
end Part0437
end FifthStrict.CloudLate
