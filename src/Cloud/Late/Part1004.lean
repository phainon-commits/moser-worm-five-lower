import Cloud.Late.Part1004Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part1004
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 1004 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 1004) := by
  rw [exactRows]
  exact goodNil
end Part1004
end FifthStrict.CloudLate
