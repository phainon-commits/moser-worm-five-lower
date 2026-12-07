import Cloud.Late.Part0643Holes
import Cloud.Late.Part0643B000
import Cloud.Late.Part0643B001
import Cloud.Late.Part0643B002
import Cloud.Late.Part0643B003
import Cloud.Late.Part0643B004
import Cloud.Late.Part0643B005
import Cloud.Late.Part0643B006
import Cloud.Late.Part0643B007
import Cloud.Late.Part0643B008
import Cloud.Late.Part0643B009
import Cloud.Late.Part0643B010
import Cloud.Late.Part0643B011
import Cloud.Late.Part0643B012
import Cloud.Late.Part0643B013
import Cloud.Late.Part0643B014
import Cloud.Late.Part0643B015
import Cloud.Late.Part0643B016
import Cloud.Late.Part0643B017
import Cloud.Late.Part0643B018
import Cloud.Late.Part0643B019
import Cloud.Late.Part0643B020
import Cloud.Late.Part0643B021
import Cloud.Late.Part0643B022
import Cloud.Late.Part0643B023
import Cloud.Late.Part0643B024
import Cloud.Late.Part0643B025
import Cloud.Late.Part0643B026
import Cloud.Late.Part0643B027
import Cloud.Late.Part0643B028
import Cloud.Late.Part0643B029
import Cloud.Late.Part0643B030
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0643
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024 ++ (batch025 ++ (batch026 ++ (batch027 ++ (batch028 ++ (batch029 ++ (batch030))))))))))))))))))))))))))))))
theorem exactRows : decode 643 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 643) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (goodAppend (batchGood024) (goodAppend (batchGood025) (goodAppend (batchGood026) (goodAppend (batchGood027) (goodAppend (batchGood028) (goodAppend (batchGood029) (batchGood030))))))))))))))))))))))))))))))
end Part0643
end FifthStrict.CloudLate
