import Cloud.Late.Part0002Holes
import Cloud.Late.Part0002B000
import Cloud.Late.Part0002B001
import Cloud.Late.Part0002B002
import Cloud.Late.Part0002B003
import Cloud.Late.Part0002B004
import Cloud.Late.Part0002B005
import Cloud.Late.Part0002B006
import Cloud.Late.Part0002B007
import Cloud.Late.Part0002B008
import Cloud.Late.Part0002B009
import Cloud.Late.Part0002B010
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0002
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010
theorem exactRows : decode 2 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 2) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (batchGood010))))))))))
end Part0002
end FifthStrict.CloudLate
