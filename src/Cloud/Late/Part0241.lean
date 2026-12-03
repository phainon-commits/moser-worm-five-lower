import Cloud.Late.Part0241Holes
import Cloud.Late.Part0241B000
import Cloud.Late.Part0241B001
import Cloud.Late.Part0241B002
import Cloud.Late.Part0241B003
import Cloud.Late.Part0241B004
import Cloud.Late.Part0241B005
import Cloud.Late.Part0241B006
import Cloud.Late.Part0241B007
import Cloud.Late.Part0241B008
import Cloud.Late.Part0241B009
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0241
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009
theorem exactRows : decode 241 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 241) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (batchGood009)))))))))
end Part0241
end FifthStrict.CloudLate
