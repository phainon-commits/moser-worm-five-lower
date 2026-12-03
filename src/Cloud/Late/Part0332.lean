import Cloud.Late.Part0332Holes
import Cloud.Late.Part0332B000
import Cloud.Late.Part0332B001
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0332
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001
theorem exactRows : decode 332 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 332) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (batchGood001)
end Part0332
end FifthStrict.CloudLate
