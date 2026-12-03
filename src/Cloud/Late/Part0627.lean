import Cloud.Late.Part0627Holes
import Cloud.Late.Part0627B000
import Cloud.Late.Part0627B001
import Cloud.Late.Part0627B002
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0627
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002
theorem exactRows : decode 627 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 627) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (batchGood002))
end Part0627
end FifthStrict.CloudLate
