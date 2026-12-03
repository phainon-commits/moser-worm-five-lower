import Cloud.Late.Part0927Holes
import Cloud.Late.Part0927B000
import Cloud.Late.Part0927B001
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0927
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001
theorem exactRows : decode 927 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 927) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (batchGood001 stop)
end Part0927
end FifthStrict.CloudLate
