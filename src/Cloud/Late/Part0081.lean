import Cloud.Late.Part0081Holes
import Cloud.Late.Part0081B000
import Cloud.Late.Part0081B001
import Cloud.Late.Part0081B002
import Cloud.Late.Part0081B003
import Cloud.Late.Part0081B004
import Cloud.Late.Part0081B005
import Cloud.Late.Part0081B006
import Cloud.Late.Part0081B007
import Cloud.Late.Part0081B008
import Cloud.Late.Part0081B009
import Cloud.Late.Part0081B010
import Cloud.Late.Part0081B011
import Cloud.Late.Part0081B012
import Cloud.Late.Part0081B013
import Cloud.Late.Part0081B014
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0081
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014
theorem exactRows : decode 81 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 81) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (batchGood014))))))))))))))
end Part0081
end FifthStrict.CloudLate
