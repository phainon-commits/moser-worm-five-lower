import Cloud.Late.Part0012Holes
import Cloud.Late.Part0012B000
import Cloud.Late.Part0012B001
import Cloud.Late.Part0012B002
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0012
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002
theorem exactRows : decode 12 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 12) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (batchGood002))
end Part0012
end FifthStrict.CloudLate
