import Cloud.Late.Part0609Holes
import Cloud.Late.Part0609B000
import Cloud.Late.Part0609B001
import Cloud.Late.Part0609B002
import Cloud.Late.Part0609B003
import Cloud.Late.Part0609B004
import Cloud.Late.Part0609B005
import Cloud.Late.Part0609B006
import Cloud.Late.Part0609B007
import Cloud.Late.Part0609B008
import Cloud.Late.Part0609B009
import Cloud.Late.Part0609B010
import Cloud.Late.Part0609B011
import Cloud.Late.Part0609B012
import Cloud.Late.Part0609B013
import Cloud.Late.Part0609B014
import Cloud.Late.Part0609B015
import Cloud.Late.Part0609B016
import Cloud.Late.Part0609B017
import Cloud.Late.Part0609B018
import Cloud.Late.Part0609B019
import Cloud.Late.Part0609B020
import Cloud.Late.Part0609B021
import Cloud.Late.Part0609B022
import Cloud.Late.Part0609B023
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0609
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023)))))))))))))))))))))))
theorem exactRows : decode 609 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 609) := by
  rw [exactRows]
  exact goodAppend (batchGood000 stop) (goodAppend (batchGood001 stop) (goodAppend (batchGood002 stop) (goodAppend (batchGood003 stop) (goodAppend (batchGood004 stop) (goodAppend (batchGood005 stop) (goodAppend (batchGood006 stop) (goodAppend (batchGood007 stop) (goodAppend (batchGood008 stop) (goodAppend (batchGood009 stop) (goodAppend (batchGood010 stop) (goodAppend (batchGood011 stop) (goodAppend (batchGood012 stop) (goodAppend (batchGood013 stop) (goodAppend (batchGood014 stop) (goodAppend (batchGood015 stop) (goodAppend (batchGood016 stop) (goodAppend (batchGood017 stop) (goodAppend (batchGood018 stop) (goodAppend (batchGood019 stop) (goodAppend (batchGood020 stop) (goodAppend (batchGood021 stop) (goodAppend (batchGood022 stop) (batchGood023 stop)))))))))))))))))))))))
end Part0609
end FifthStrict.CloudLate
