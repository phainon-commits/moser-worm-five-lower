import Cloud.Late.Part0944Holes
import Cloud.Late.Part0944B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0944
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000
theorem exactRows : decode 944 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 944) := by
  rw [exactRows]
  exact batchGood000
end Part0944
end FifthStrict.CloudLate
