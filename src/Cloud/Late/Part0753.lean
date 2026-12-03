import Cloud.Late.Part0753Holes
import Cloud.Late.Part0753B000
import Cloud.Late.Part0753B001
import Cloud.Late.Part0753B002
import Cloud.Late.Part0753B003
import Cloud.Late.Part0753B004
import Cloud.Late.Part0753B005
import Cloud.Late.Part0753B006
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0753
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006
theorem exactRows : decode 753 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 753) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (batchGood006))))))
end Part0753
end FifthStrict.CloudLate
