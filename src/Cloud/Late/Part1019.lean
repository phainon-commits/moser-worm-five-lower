import Cloud.Late.Part1019Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part1019
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 1019 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 1019) := by
  rw [exactRows]
  exact goodNil
end Part1019
end FifthStrict.CloudLate
