import Cloud.Late.Part1022Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part1022
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 1022 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 1022) := by
  rw [exactRows]
  exact goodNil
end Part1022
end FifthStrict.CloudLate
