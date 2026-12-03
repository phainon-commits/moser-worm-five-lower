import Cloud.Late.Part0737Holes
import Cloud.Late.Part0737B000
import Cloud.Late.Part0737B001
import Cloud.Late.Part0737B002
import Cloud.Late.Part0737B003
import Cloud.Late.Part0737B004
import Cloud.Late.Part0737B005
import Cloud.Late.Part0737B006
import Cloud.Late.Part0737B007
import Cloud.Late.Part0737B008
import Cloud.Late.Part0737B009
import Cloud.Late.Part0737B010
import Cloud.Late.Part0737B011
import Cloud.Late.Part0737B012
import Cloud.Late.Part0737B013
import Cloud.Late.Part0737B014
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0737
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014
theorem exactRows : decode 737 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 737) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (goodAppend (batchGood001 stop) (goodAppend (batchGood002 stop) (goodAppend (batchGood003 stop) (goodAppend (batchGood004 stop) (goodAppend (batchGood005 stop) (goodAppend (batchGood006 stop) (goodAppend (batchGood007 stop) (goodAppend (batchGood008 stop) (goodAppend (batchGood009 stop) (goodAppend (batchGood010 stop) (goodAppend (batchGood011 stop) (goodAppend (batchGood012 stop) (goodAppend (batchGood013 stop) (batchGood014 stop))))))))))))))
end Part0737
end FifthStrict.CloudLate
