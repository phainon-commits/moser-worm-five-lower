import Cloud.Late.Part0529Holes
import Cloud.Late.Part0529B000
import Cloud.Late.Part0529B001
import Cloud.Late.Part0529B002
import Cloud.Late.Part0529B003
import Cloud.Late.Part0529B004
import Cloud.Late.Part0529B005
import Cloud.Late.Part0529B006
import Cloud.Late.Part0529B007
import Cloud.Late.Part0529B008
import Cloud.Late.Part0529B009
import Cloud.Late.Part0529B010
import Cloud.Late.Part0529B011
import Cloud.Late.Part0529B012
import Cloud.Late.Part0529B013
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0529
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013
theorem exactRows : decode 529 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 529) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (batchGood013)))))))))))))
end Part0529
end FifthStrict.CloudLate
