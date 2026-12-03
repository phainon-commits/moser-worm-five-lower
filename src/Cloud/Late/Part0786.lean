import Cloud.Late.Part0786Holes
import Cloud.Late.Part0786B000
import Cloud.Late.Part0786B001
import Cloud.Late.Part0786B002
import Cloud.Late.Part0786B003
import Cloud.Late.Part0786B004
import Cloud.Late.Part0786B005
import Cloud.Late.Part0786B006
import Cloud.Late.Part0786B007
import Cloud.Late.Part0786B008
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0786
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008
theorem exactRows : decode 786 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 786) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (batchGood008))))))))
end Part0786
end FifthStrict.CloudLate
