import Cloud.Late.Part0770Holes
import Cloud.Late.Part0770B000
import Cloud.Late.Part0770B001
import Cloud.Late.Part0770B002
import Cloud.Late.Part0770B003
import Cloud.Late.Part0770B004
import Cloud.Late.Part0770B005
import Cloud.Late.Part0770B006
import Cloud.Late.Part0770B007
import Cloud.Late.Part0770B008
import Cloud.Late.Part0770B009
import Cloud.Late.Part0770B010
import Cloud.Late.Part0770B011
import Cloud.Late.Part0770B012
import Cloud.Late.Part0770B013
import Cloud.Late.Part0770B014
import Cloud.Late.Part0770B015
import Cloud.Late.Part0770B016
import Cloud.Late.Part0770B017
import Cloud.Late.Part0770B018
import Cloud.Late.Part0770B019
import Cloud.Late.Part0770B020
import Cloud.Late.Part0770B021
import Cloud.Late.Part0770B022
import Cloud.Late.Part0770B023
import Cloud.Late.Part0770B024
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0770
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024))))))))))))))))))))))))
theorem exactRows : decode 770 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 770) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (batchGood024))))))))))))))))))))))))
end Part0770
end FifthStrict.CloudLate
