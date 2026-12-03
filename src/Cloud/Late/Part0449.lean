import Cloud.Late.Part0449Holes
import Cloud.Late.Part0449B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0449
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000
theorem exactRows : decode 449 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 449) := by
  rw [exactRows]
  exact batchGood000 stop
end Part0449
end FifthStrict.CloudLate
