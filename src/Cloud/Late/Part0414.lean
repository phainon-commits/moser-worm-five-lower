import Cloud.Late.Part0414Holes
import Cloud.Late.Part0414B000
import Cloud.Late.Part0414B001
import Cloud.Late.Part0414B002
import Cloud.Late.Part0414B003
import Cloud.Late.Part0414B004
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0414
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004
theorem exactRows : decode 414 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 414) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (batchGood004))))
end Part0414
end FifthStrict.CloudLate
