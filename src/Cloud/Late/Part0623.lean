import Cloud.Late.Part0623Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0623
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 623 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 623) := by
  rw [exactRows]
  exact goodNil
end Part0623
end FifthStrict.CloudLate
