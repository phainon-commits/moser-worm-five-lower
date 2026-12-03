import Cloud.Late.Part0765Holes
import Cloud.Late.Part0765B000
import Cloud.Late.Part0765B001
import Cloud.Late.Part0765B002
import Cloud.Late.Part0765B003
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0765
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003
theorem exactRows : decode 765 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 765) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (batchGood003)))
end Part0765
end FifthStrict.CloudLate
