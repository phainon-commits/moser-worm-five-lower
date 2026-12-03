import Cloud.Late.Part0065Holes
import Cloud.Late.Part0065B000
import Cloud.Late.Part0065B001
import Cloud.Late.Part0065B002
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0065
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002
theorem exactRows : decode 65 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 65) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (batchGood002))
end Part0065
end FifthStrict.CloudLate
