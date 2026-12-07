import Cloud.Late.Part0015Holes
import Cloud.Late.Part0015B000
import Cloud.Late.Part0015B001
import Cloud.Late.Part0015B002
import Cloud.Late.Part0015B003
import Cloud.Late.Part0015B004
import Cloud.Late.Part0015B005
import Cloud.Late.Part0015B006
import Cloud.Late.Part0015B007
import Cloud.Late.Part0015B008
import Cloud.Late.Part0015B009
import Cloud.Late.Part0015B010
import Cloud.Late.Part0015B011
import Cloud.Late.Part0015B012
import Cloud.Late.Part0015B013
import Cloud.Late.Part0015B014
import Cloud.Late.Part0015B015
import Cloud.Late.Part0015B016
import Cloud.Late.Part0015B017
import Cloud.Late.Part0015B018
import Cloud.Late.Part0015B019
import Cloud.Late.Part0015B020
import Cloud.Late.Part0015B021
import Cloud.Late.Part0015B022
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0015
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022))))))))))))))))))))))
theorem exactRows : decode 15 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 15) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (batchGood022))))))))))))))))))))))
end Part0015
end FifthStrict.CloudLate
