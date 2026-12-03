import Cloud.Late.Part0123Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0123
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 123 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 123) := by
  rw [exactRows]
  exact goodNil
end Part0123
end FifthStrict.CloudLate
