import Cloud.Late.Part0366Holes
import Cloud.Late.Part0366B000
import Cloud.Late.Part0366B001
import Cloud.Late.Part0366B002
import Cloud.Late.Part0366B003
import Cloud.Late.Part0366B004
import Cloud.Late.Part0366B005
import Cloud.Late.Part0366B006
import Cloud.Late.Part0366B007
import Cloud.Late.Part0366B008
import Cloud.Late.Part0366B009
import Cloud.Late.Part0366B010
import Cloud.Late.Part0366B011
import Cloud.Late.Part0366B012
import Cloud.Late.Part0366B013
import Cloud.Late.Part0366B014
import Cloud.Late.Part0366B015
import Cloud.Late.Part0366B016
import Cloud.Late.Part0366B017
import Cloud.Late.Part0366B018
import Cloud.Late.Part0366B019
import Cloud.Late.Part0366B020
import Cloud.Late.Part0366B021
import Cloud.Late.Part0366B022
import Cloud.Late.Part0366B023
import Cloud.Late.Part0366B024
import Cloud.Late.Part0366B025
import Cloud.Late.Part0366B026
import Cloud.Late.Part0366B027
import Cloud.Late.Part0366B028
import Cloud.Late.Part0366B029
import Cloud.Late.Part0366B030
import Cloud.Late.Part0366B031
import Cloud.Late.Part0366B032
import Cloud.Late.Part0366B033
import Cloud.Late.Part0366B034
import Cloud.Late.Part0366B035
import Cloud.Late.Part0366B036
import Cloud.Late.Part0366B037
import Cloud.Late.Part0366B038
import Cloud.Late.Part0366B039
import Cloud.Late.Part0366B040
import Cloud.Late.Part0366B041
import Cloud.Late.Part0366B042
import Cloud.Late.Part0366B043
import Cloud.Late.Part0366B044
import Cloud.Late.Part0366B045
import Cloud.Late.Part0366B046
import Cloud.Late.Part0366B047
import Cloud.Late.Part0366B048
import Cloud.Late.Part0366B049
import Cloud.Late.Part0366B050
import Cloud.Late.Part0366B051
import Cloud.Late.Part0366B052
import Cloud.Late.Part0366B053
import Cloud.Late.Part0366B054
import Cloud.Late.Part0366B055
import Cloud.Late.Part0366B056
import Cloud.Late.Part0366B057
import Cloud.Late.Part0366B058
import Cloud.Late.Part0366B059
import Cloud.Late.Part0366B060
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0366
def rows : List (WormCoverage.Historical.Later.SourceId × Box) := batch000 ++ (batch001 ++ (batch002 ++ (batch003 ++ (batch004 ++ (batch005 ++ (batch006 ++ (batch007 ++ (batch008 ++ (batch009 ++ (batch010 ++ (batch011 ++ (batch012 ++ (batch013 ++ (batch014 ++ (batch015 ++ (batch016 ++ (batch017 ++ (batch018 ++ (batch019 ++ (batch020 ++ (batch021 ++ (batch022 ++ (batch023 ++ (batch024 ++ (batch025 ++ (batch026 ++ (batch027 ++ (batch028 ++ (batch029 ++ (batch030 ++ (batch031 ++ (batch032 ++ (batch033 ++ (batch034 ++ (batch035 ++ (batch036 ++ (batch037 ++ (batch038 ++ (batch039 ++ (batch040 ++ (batch041 ++ (batch042 ++ (batch043 ++ (batch044 ++ (batch045 ++ (batch046 ++ (batch047 ++ (batch048 ++ (batch049 ++ (batch050 ++ (batch051 ++ (batch052 ++ (batch053 ++ (batch054 ++ (batch055 ++ (batch056 ++ (batch057 ++ (batch058 ++ (batch059 ++ (batch060))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem exactRows : decode 366 = rows := by native_decide
theorem route (stop : Holes) : Good (decode 366) := by
  rw [exactRows]
  exact goodAppend (batchGood000) (goodAppend (batchGood001) (goodAppend (batchGood002) (goodAppend (batchGood003) (goodAppend (batchGood004) (goodAppend (batchGood005) (goodAppend (batchGood006) (goodAppend (batchGood007) (goodAppend (batchGood008) (goodAppend (batchGood009) (goodAppend (batchGood010) (goodAppend (batchGood011) (goodAppend (batchGood012) (goodAppend (batchGood013) (goodAppend (batchGood014) (goodAppend (batchGood015) (goodAppend (batchGood016) (goodAppend (batchGood017) (goodAppend (batchGood018) (goodAppend (batchGood019) (goodAppend (batchGood020) (goodAppend (batchGood021) (goodAppend (batchGood022) (goodAppend (batchGood023) (goodAppend (batchGood024) (goodAppend (batchGood025) (goodAppend (batchGood026) (goodAppend (batchGood027) (goodAppend (batchGood028) (goodAppend (batchGood029) (goodAppend (batchGood030) (goodAppend (batchGood031) (goodAppend (batchGood032) (goodAppend (batchGood033) (goodAppend (batchGood034) (goodAppend (batchGood035) (goodAppend (batchGood036) (goodAppend (batchGood037) (goodAppend (batchGood038) (goodAppend (batchGood039) (goodAppend (batchGood040) (goodAppend (batchGood041) (goodAppend (batchGood042) (goodAppend (batchGood043) (goodAppend (batchGood044) (goodAppend (batchGood045) (goodAppend (batchGood046) (goodAppend (batchGood047) (goodAppend (batchGood048) (goodAppend (batchGood049) (goodAppend (batchGood050) (goodAppend (batchGood051) (goodAppend (batchGood052) (goodAppend (batchGood053) (goodAppend (batchGood054) (goodAppend (batchGood055) (goodAppend (batchGood056) (goodAppend (batchGood057) (goodAppend (batchGood058) (goodAppend (batchGood059) (batchGood060))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Part0366
end FifthStrict.CloudLate
