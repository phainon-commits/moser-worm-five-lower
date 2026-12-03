import Cloud.Late.Part0159Holes
import Cloud.Late.Part0159B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0159
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000
theorem exactRows : decode 159 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 159) := by
  rw [exactRows]
  exact batchGood000 stop
end Part0159
end FifthStrict.CloudLate
