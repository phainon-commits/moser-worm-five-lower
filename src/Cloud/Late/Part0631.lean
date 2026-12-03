import Cloud.Late.Part0631Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0631
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 631 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 631) := by
  rw [exactRows]
  exact goodNil
end Part0631
end FifthStrict.CloudLate
