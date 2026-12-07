import Cloud.Late.Part0638Holes
import Cloud.Late.Part0638B000
import Cloud.Late.Part0638B001
import Cloud.Late.Part0638B002
import Cloud.Late.Part0638B003
import Cloud.Late.Part0638B004
import Cloud.Late.Part0638B005
import Cloud.Late.Part0638B006
import Cloud.Late.Part0638B007
import Cloud.Late.Part0638B008
import Cloud.Late.Part0638B009
import Cloud.Late.Part0638B010
import Cloud.Late.Part0638B011
import Cloud.Late.Part0638B012
import Cloud.Late.Part0638B013
import Cloud.Late.Part0638B014
import Cloud.Late.Part0638B015
import Cloud.Late.Part0638B016
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0638
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016))))))))))))))))
theorem exactRows : decode 638 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 638) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (batchGood016))))))))))))))))
end Part0638
end FifthStrict.CloudLate
