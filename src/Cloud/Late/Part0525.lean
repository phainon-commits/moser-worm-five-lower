import Cloud.Late.Part0525Holes
import Cloud.Late.Part0525B000
import Cloud.Late.Part0525B001
import Cloud.Late.Part0525B002
import Cloud.Late.Part0525B003
import Cloud.Late.Part0525B004
import Cloud.Late.Part0525B005
import Cloud.Late.Part0525B006
import Cloud.Late.Part0525B007
import Cloud.Late.Part0525B008
import Cloud.Late.Part0525B009
import Cloud.Late.Part0525B010
import Cloud.Late.Part0525B011
import Cloud.Late.Part0525B012
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0525
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012
theorem exactRows : decode 525 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 525) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (batchGood012))))))))))))
end Part0525
end FifthStrict.CloudLate
