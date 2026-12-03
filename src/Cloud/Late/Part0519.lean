import Cloud.Late.Part0519Holes
import Cloud.Late.Part0519B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0519
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000
theorem exactRows : decode 519 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 519) := by
  rw [exactRows]
  exact batchGood000
end Part0519
end FifthStrict.CloudLate
