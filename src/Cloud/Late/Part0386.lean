import Cloud.Late.Part0386Holes
import Cloud.Late.Part0386B000
import Cloud.Late.Part0386B001
import Cloud.Late.Part0386B002
import Cloud.Late.Part0386B003
import Cloud.Late.Part0386B004
import Cloud.Late.Part0386B005
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0386
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005
theorem exactRows : decode 386 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 386) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (batchGood005)))))
end Part0386
end FifthStrict.CloudLate
