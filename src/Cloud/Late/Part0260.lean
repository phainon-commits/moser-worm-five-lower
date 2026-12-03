import Cloud.Late.Part0260Holes
import Cloud.Late.Part0260B000
import Cloud.Late.Part0260B001
import Cloud.Late.Part0260B002
import Cloud.Late.Part0260B003
import Cloud.Late.Part0260B004
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0260
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004
theorem exactRows : decode 260 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 260) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (batchGood004))))
end Part0260
end FifthStrict.CloudLate
