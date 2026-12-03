import Cloud.Late.Part0225Holes
import Cloud.Late.Part0225B000
import Cloud.Late.Part0225B001
import Cloud.Late.Part0225B002
import Cloud.Late.Part0225B003
import Cloud.Late.Part0225B004
import Cloud.Late.Part0225B005
import Cloud.Late.Part0225B006
import Cloud.Late.Part0225B007
import Cloud.Late.Part0225B008
import Cloud.Late.Part0225B009
import Cloud.Late.Part0225B010
import Cloud.Late.Part0225B011
import Cloud.Late.Part0225B012
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0225
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012
theorem exactRows : decode 225 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 225) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (goodAppend (batchGood001 stop) (goodAppend (batchGood002 stop) (goodAppend (batchGood003 stop) (goodAppend (batchGood004 stop) (goodAppend (batchGood005 stop) (goodAppend (batchGood006 stop) (goodAppend (batchGood007 stop) (goodAppend (batchGood008 stop) (goodAppend (batchGood009 stop) (goodAppend (batchGood010 stop) (goodAppend (batchGood011 stop) (batchGood012 stop))))))))))))
end Part0225
end FifthStrict.CloudLate
