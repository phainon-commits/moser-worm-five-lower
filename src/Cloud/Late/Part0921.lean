import Cloud.Late.Part0921Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0921
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 921 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 921) := by
  rw [exactRows]
  exact goodNil
end Part0921
end FifthStrict.CloudLate
