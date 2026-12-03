import Cloud.Late.Part0282Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0282
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 282 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 282) := by
  rw [exactRows]
  exact goodNil
end Part0282
end FifthStrict.CloudLate
