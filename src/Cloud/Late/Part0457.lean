import Cloud.Late.Part0457Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0457
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 457 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 457) := by
  rw [exactRows]
  exact goodNil
end Part0457
end FifthStrict.CloudLate
