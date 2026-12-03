import Cloud.Late.Part0715Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0715
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 715 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 715) := by
  rw [exactRows]
  exact goodNil
end Part0715
end FifthStrict.CloudLate
