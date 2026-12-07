import Cloud.Late.Part0832Holes
import Cloud.Late.Part0832B000
import Cloud.Late.Part0832B001
import Cloud.Late.Part0832B002
import Cloud.Late.Part0832B003
import Cloud.Late.Part0832B004
import Cloud.Late.Part0832B005
import Cloud.Late.Part0832B006
import Cloud.Late.Part0832B007
import Cloud.Late.Part0832B008
import Cloud.Late.Part0832B009
import Cloud.Late.Part0832B010
import Cloud.Late.Part0832B011
import Cloud.Late.Part0832B012
import Cloud.Late.Part0832B013
import Cloud.Late.Part0832B014
import Cloud.Late.Part0832B015
import Cloud.Late.Part0832B016
import Cloud.Late.Part0832B017
import Cloud.Late.Part0832B018
import Cloud.Late.Part0832B019
import Cloud.Late.Part0832B020
import Cloud.Late.Part0832B021
import Cloud.Late.Part0832B022
import Cloud.Late.Part0832B023
import Cloud.Late.Part0832B024
import Cloud.Late.Part0832B025
import Cloud.Late.Part0832B026
import Cloud.Late.Part0832B027
import Cloud.Late.Part0832B028
import Cloud.Late.Part0832B029
import Cloud.Late.Part0832B030
import Cloud.Late.Part0832B031
import Cloud.Late.Part0832B032
import Cloud.Late.Part0832B033
import Cloud.Late.Part0832B034
import Cloud.Late.Part0832B035
import Cloud.Late.Part0832B036
import Cloud.Late.Part0832B037
import Cloud.Late.Part0832B038
import Cloud.Late.Part0832B039
import Cloud.Late.Part0832B040
import Cloud.Late.Part0832B041
import Cloud.Late.Part0832B042
import Cloud.Late.Part0832B043
import Cloud.Late.Part0832B044
import Cloud.Late.Part0832B045
import Cloud.Late.Part0832B046
import Cloud.Late.Part0832B047
import Cloud.Late.Part0832B048
import Cloud.Late.Part0832B049
import Cloud.Late.Part0832B050
import Cloud.Late.Part0832B051
import Cloud.Late.Part0832B052
import Cloud.Late.Part0832B053
import Cloud.Late.Part0832B054
import Cloud.Late.Part0832B055
import Cloud.Late.Part0832B056
import Cloud.Late.Part0832B057
import Cloud.Late.Part0832B058
import Cloud.Late.Part0832B059
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0832
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024 ++ (batch025 ++ (batch026 ++ (batch027 ++ (batch028 ++ (batch029 ++ (batch030 ++ (batch031 ++ (batch032 ++ (batch033 ++ (batch034 ++ (batch035 ++ (batch036 ++ (batch037 ++ (batch038 ++ (batch039 ++ (batch040 ++ (batch041 ++ (batch042 ++ (batch043 ++ (batch044 ++ (batch045 ++ (batch046 ++ (batch047 ++ (batch048 ++ (batch049 ++ (batch050 ++ (batch051 ++ (batch052 ++ (batch053 ++ (batch054 ++ (batch055 ++ (batch056 ++ (batch057 ++ (batch058 ++ (batch059)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem exactRows : decode 832 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 832) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (goodAppend (batchGood024) (goodAppend (batchGood025) (goodAppend (batchGood026) (goodAppend (batchGood027) (goodAppend (batchGood028) (goodAppend (batchGood029) (goodAppend (batchGood030) (goodAppend (batchGood031) (goodAppend (batchGood032) (goodAppend (batchGood033) (goodAppend (batchGood034) (goodAppend (batchGood035) (goodAppend (batchGood036) (goodAppend (batchGood037) (goodAppend (batchGood038) (goodAppend (batchGood039) (goodAppend (batchGood040) (goodAppend (batchGood041) (goodAppend (batchGood042) (goodAppend (batchGood043) (goodAppend (batchGood044) (goodAppend (batchGood045) (goodAppend (batchGood046) (goodAppend (batchGood047) (goodAppend (batchGood048) (goodAppend (batchGood049) (goodAppend (batchGood050) (goodAppend (batchGood051) (goodAppend (batchGood052) (goodAppend (batchGood053) (goodAppend (batchGood054) (goodAppend (batchGood055) (goodAppend (batchGood056) (goodAppend (batchGood057) (goodAppend (batchGood058) (batchGood059)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Part0832
end FifthStrict.CloudLate
