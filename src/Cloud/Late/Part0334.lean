import Cloud.Late.Part0334Holes
import Cloud.Late.Part0334B000
import Cloud.Late.Part0334B001
import Cloud.Late.Part0334B002
import Cloud.Late.Part0334B003
import Cloud.Late.Part0334B004
import Cloud.Late.Part0334B005
import Cloud.Late.Part0334B006
import Cloud.Late.Part0334B007
import Cloud.Late.Part0334B008
import Cloud.Late.Part0334B009
import Cloud.Late.Part0334B010
import Cloud.Late.Part0334B011
import Cloud.Late.Part0334B012
import Cloud.Late.Part0334B013
import Cloud.Late.Part0334B014
import Cloud.Late.Part0334B015
import Cloud.Late.Part0334B016
import Cloud.Late.Part0334B017
import Cloud.Late.Part0334B018
import Cloud.Late.Part0334B019
import Cloud.Late.Part0334B020
import Cloud.Late.Part0334B021
import Cloud.Late.Part0334B022
import Cloud.Late.Part0334B023
import Cloud.Late.Part0334B024
import Cloud.Late.Part0334B025
import Cloud.Late.Part0334B026
import Cloud.Late.Part0334B027
import Cloud.Late.Part0334B028
import Cloud.Late.Part0334B029
import Cloud.Late.Part0334B030
import Cloud.Late.Part0334B031
import Cloud.Late.Part0334B032
import Cloud.Late.Part0334B033
import Cloud.Late.Part0334B034
import Cloud.Late.Part0334B035
import Cloud.Late.Part0334B036
import Cloud.Late.Part0334B037
import Cloud.Late.Part0334B038
import Cloud.Late.Part0334B039
import Cloud.Late.Part0334B040
import Cloud.Late.Part0334B041
import Cloud.Late.Part0334B042
import Cloud.Late.Part0334B043
import Cloud.Late.Part0334B044
import Cloud.Late.Part0334B045
import Cloud.Late.Part0334B046
import Cloud.Late.Part0334B047
import Cloud.Late.Part0334B048
import Cloud.Late.Part0334B049
import Cloud.Late.Part0334B050
import Cloud.Late.Part0334B051
import Cloud.Late.Part0334B052
import Cloud.Late.Part0334B053
import Cloud.Late.Part0334B054
import Cloud.Late.Part0334B055
import Cloud.Late.Part0334B056
import Cloud.Late.Part0334B057
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0334
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024 ++ (batch025 ++ (batch026 ++ (batch027 ++ (batch028 ++ (batch029 ++ (batch030 ++ (batch031 ++ (batch032 ++ (batch033 ++ (batch034 ++ (batch035 ++ (batch036 ++ (batch037 ++ (batch038 ++ (batch039 ++ (batch040 ++ (batch041 ++ (batch042 ++ (batch043 ++ (batch044 ++ (batch045 ++ (batch046 ++ (batch047 ++ (batch048 ++ (batch049 ++ (batch050 ++ (batch051 ++ (batch052 ++ (batch053 ++ (batch054 ++ (batch055 ++ (batch056 ++ (batch057)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem exactRows : decode 334 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 334) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (goodAppend (batchGood024) (goodAppend (batchGood025) (goodAppend (batchGood026) (goodAppend (batchGood027) (goodAppend (batchGood028) (goodAppend (batchGood029) (goodAppend (batchGood030) (goodAppend (batchGood031) (goodAppend (batchGood032) (goodAppend (batchGood033) (goodAppend (batchGood034) (goodAppend (batchGood035) (goodAppend (batchGood036) (goodAppend (batchGood037) (goodAppend (batchGood038) (goodAppend (batchGood039) (goodAppend (batchGood040) (goodAppend (batchGood041) (goodAppend (batchGood042) (goodAppend (batchGood043) (goodAppend (batchGood044) (goodAppend (batchGood045) (goodAppend (batchGood046) (goodAppend (batchGood047) (goodAppend (batchGood048) (goodAppend (batchGood049) (goodAppend (batchGood050) (goodAppend (batchGood051) (goodAppend (batchGood052) (goodAppend (batchGood053) (goodAppend (batchGood054) (goodAppend (batchGood055) (goodAppend (batchGood056) (batchGood057)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Part0334
end FifthStrict.CloudLate
