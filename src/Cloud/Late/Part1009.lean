import Cloud.Late.Part1009Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part1009
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 1009 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 1009) := by
  rw [exactRows]
  exact goodNil
end Part1009
end FifthStrict.CloudLate
