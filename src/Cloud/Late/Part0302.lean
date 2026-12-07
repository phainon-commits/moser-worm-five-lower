import Cloud.Late.Part0302Holes
import Cloud.Late.Part0302B000
import Cloud.Late.Part0302B001
import Cloud.Late.Part0302B002
import Cloud.Late.Part0302B003
import Cloud.Late.Part0302B004
import Cloud.Late.Part0302B005
import Cloud.Late.Part0302B006
import Cloud.Late.Part0302B007
import Cloud.Late.Part0302B008
import Cloud.Late.Part0302B009
import Cloud.Late.Part0302B010
import Cloud.Late.Part0302B011
import Cloud.Late.Part0302B012
import Cloud.Late.Part0302B013
import Cloud.Late.Part0302B014
import Cloud.Late.Part0302B015
import Cloud.Late.Part0302B016
import Cloud.Late.Part0302B017
import Cloud.Late.Part0302B018
import Cloud.Late.Part0302B019
import Cloud.Late.Part0302B020
import Cloud.Late.Part0302B021
import Cloud.Late.Part0302B022
import Cloud.Late.Part0302B023
import Cloud.Late.Part0302B024
import Cloud.Late.Part0302B025
import Cloud.Late.Part0302B026
import Cloud.Late.Part0302B027
import Cloud.Late.Part0302B028
import Cloud.Late.Part0302B029
import Cloud.Late.Part0302B030
import Cloud.Late.Part0302B031
import Cloud.Late.Part0302B032
import Cloud.Late.Part0302B033
import Cloud.Late.Part0302B034
import Cloud.Late.Part0302B035
import Cloud.Late.Part0302B036
import Cloud.Late.Part0302B037
import Cloud.Late.Part0302B038
import Cloud.Late.Part0302B039
import Cloud.Late.Part0302B040
import Cloud.Late.Part0302B041
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0302
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024 ++ (batch025 ++ (batch026 ++ (batch027 ++ (batch028 ++ (batch029 ++ (batch030 ++ (batch031 ++ (batch032 ++ (batch033 ++ (batch034 ++ (batch035 ++ (batch036 ++ (batch037 ++ (batch038 ++ (batch039 ++ (batch040 ++ (batch041)))))))))))))))))))))))))))))))))))))))))
theorem exactRows : decode 302 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 302) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (goodAppend (batchGood024) (goodAppend (batchGood025) (goodAppend (batchGood026) (goodAppend (batchGood027) (goodAppend (batchGood028) (goodAppend (batchGood029) (goodAppend (batchGood030) (goodAppend (batchGood031) (goodAppend (batchGood032) (goodAppend (batchGood033) (goodAppend (batchGood034) (goodAppend (batchGood035) (goodAppend (batchGood036) (goodAppend (batchGood037) (goodAppend (batchGood038) (goodAppend (batchGood039) (goodAppend (batchGood040) (batchGood041)))))))))))))))))))))))))))))))))))))))))
end Part0302
end FifthStrict.CloudLate
