import Cloud.Late.Part0992Holes
import Cloud.Late.Part0992B000
import Cloud.Late.Part0992B001
import Cloud.Late.Part0992B002
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0992
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002
theorem exactRows : decode 992 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 992) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (goodAppend (batchGood001 stop) (batchGood002 stop))
end Part0992
end FifthStrict.CloudLate
