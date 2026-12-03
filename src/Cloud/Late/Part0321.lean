import Cloud.Late.Part0321Holes
import Cloud.Late.Part0321B000
import Cloud.Late.Part0321B001
import Cloud.Late.Part0321B002
import Cloud.Late.Part0321B003
import Cloud.Late.Part0321B004
import Cloud.Late.Part0321B005
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0321
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005
theorem exactRows : decode 321 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 321) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (goodAppend (batchGood001 stop) (goodAppend (batchGood002 stop) (goodAppend (batchGood003 stop) (goodAppend (batchGood004 stop) (batchGood005 stop)))))
end Part0321
end FifthStrict.CloudLate
