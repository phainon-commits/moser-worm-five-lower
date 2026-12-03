import Cloud.Late.Part0080Holes
import Cloud.Late.Part0080B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0080
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000
theorem exactRows : decode 80 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 80) := by
  rw [exactRows]
  exact batchGood000
end Part0080
end FifthStrict.CloudLate
