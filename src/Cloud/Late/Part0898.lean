import Cloud.Late.Part0898Holes
import Cloud.Late.Part0898B000
import Cloud.Late.Part0898B001
import Cloud.Late.Part0898B002
import Cloud.Late.Part0898B003
import Cloud.Late.Part0898B004
import Cloud.Late.Part0898B005
import Cloud.Late.Part0898B006
import Cloud.Late.Part0898B007
import Cloud.Late.Part0898B008
import Cloud.Late.Part0898B009
import Cloud.Late.Part0898B010
import Cloud.Late.Part0898B011
import Cloud.Late.Part0898B012
import Cloud.Late.Part0898B013
import Cloud.Late.Part0898B014
import Cloud.Late.Part0898B015
import Cloud.Late.Part0898B016
import Cloud.Late.Part0898B017
import Cloud.Late.Part0898B018
import Cloud.Late.Part0898B019
import Cloud.Late.Part0898B020
import Cloud.Late.Part0898B021
import Cloud.Late.Part0898B022
import Cloud.Late.Part0898B023
import Cloud.Late.Part0898B024
import Cloud.Late.Part0898B025
import Cloud.Late.Part0898B026
import Cloud.Late.Part0898B027
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0898
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024 ++ (batch025 ++ (batch026 ++ (batch027)))))))))))))))))))))))))))
theorem exactRows : decode 898 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 898) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (goodAppend (batchGood024) (goodAppend (batchGood025) (goodAppend (batchGood026) (batchGood027)))))))))))))))))))))))))))
end Part0898
end FifthStrict.CloudLate
