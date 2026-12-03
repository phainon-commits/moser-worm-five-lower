import Cloud.Late.Part0131Holes
import Cloud.Late.Part0131B000
import Cloud.Late.Part0131B001
import Cloud.Late.Part0131B002
import Cloud.Late.Part0131B003
import Cloud.Late.Part0131B004
import Cloud.Late.Part0131B005
import Cloud.Late.Part0131B006
import Cloud.Late.Part0131B007
import Cloud.Late.Part0131B008
import Cloud.Late.Part0131B009
import Cloud.Late.Part0131B010
import Cloud.Late.Part0131B011
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0131
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011
theorem exactRows : decode 131 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 131) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (batchGood011)))))))))))
end Part0131
end FifthStrict.CloudLate
