import Cloud.Late.Part0420Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0420
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := []
theorem exactRows : decode 420 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 420) := by
  rw [exactRows]
  exact goodNil
end Part0420
end FifthStrict.CloudLate
