import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryFloor0047
import Dec03.CloudFourPrimaryFloor0048
import Dec03.CloudFourPrimaryFloor0049
import Dec03.CloudFourPrimaryFloor0050
import Dec03.CloudFourPrimaryFloor0051
import Dec03.CloudFourPrimaryFloor0052
import Dec03.CloudFourPrimaryFloor0053
import Dec03.CloudFourPrimaryFloor0054
import Dec03.CloudFourPrimaryFloor0055
import Dec03.CloudFourPrimaryFloor0056
import Dec03.CloudFourPrimaryFloor0057
import Dec03.CloudFourPrimaryFloor0058
import Dec03.CloudFourPrimaryFloor0059
import Dec03.CloudFourPrimaryFloor0060
import Dec03.CloudFourPrimaryFloor0061
import Dec03.CloudFourPrimaryFloor0062
import Dec03.CloudFourPrimaryFloor0063
import Dec03.CloudFourPrimaryFloor0064
import Dec03.CloudFourPrimaryFloor0065
import Dec03.CloudFourPrimaryFloor0066
import Dec03.CloudFourPrimaryFloor0067
import Dec03.CloudFourPrimaryFloor0068
import Dec03.CloudFourPrimaryFloor0069
import Dec03.CloudFourPrimaryFloor0070
import Dec03.CloudFourPrimaryFloor0071
import Dec03.CloudFourPrimaryFloor0072
import Dec03.CloudFourPrimaryFloor0073
import Dec03.CloudFourPrimaryFloor0074
import Dec03.CloudFourPrimaryFloor0075
import Dec03.CloudFourPrimaryFloor0076
import Dec03.CloudFourPrimaryFloor0077
import Dec03.CloudFourPrimaryFloor0078
import Dec03.CloudFourPrimaryFloor0079
import Dec03.CloudFourPrimaryFloor0080
import Dec03.CloudFourPrimaryFloor0081
import Dec03.CloudFourPrimaryFloor0082
import Dec03.CloudFourPrimaryFloor0083
import Dec03.CloudFourPrimaryFloor0084
import Dec03.CloudFourPrimaryFloor0085
import Dec03.CloudFourPrimaryFloor0086
import Dec03.CloudFourPrimaryFloor0087
import Dec03.CloudFourPrimaryFloor0088
import Dec03.CloudFourPrimaryFloor0089
import Dec03.CloudFourPrimaryFloor0090
import Dec03.CloudFourPrimaryFloor0091
import Dec03.CloudFourPrimaryFloor0092
import Dec03.CloudFourPrimaryFloor0093
import Dec03.CloudFourPrimaryFloor0094
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0006
def cuts : List Cut := CloudFourPrimaryFloor0047.cuts ++ CloudFourPrimaryFloor0048.cuts ++ CloudFourPrimaryFloor0049.cuts ++ CloudFourPrimaryFloor0050.cuts ++ CloudFourPrimaryFloor0051.cuts ++ CloudFourPrimaryFloor0052.cuts ++ CloudFourPrimaryFloor0053.cuts ++ CloudFourPrimaryFloor0054.cuts ++ CloudFourPrimaryFloor0055.cuts ++ CloudFourPrimaryFloor0056.cuts ++ CloudFourPrimaryFloor0057.cuts ++ CloudFourPrimaryFloor0058.cuts ++ CloudFourPrimaryFloor0059.cuts ++ CloudFourPrimaryFloor0060.cuts ++ CloudFourPrimaryFloor0061.cuts ++ CloudFourPrimaryFloor0062.cuts ++ CloudFourPrimaryFloor0063.cuts ++ CloudFourPrimaryFloor0064.cuts ++ CloudFourPrimaryFloor0065.cuts ++ CloudFourPrimaryFloor0066.cuts ++ CloudFourPrimaryFloor0067.cuts ++ CloudFourPrimaryFloor0068.cuts ++ CloudFourPrimaryFloor0069.cuts ++ CloudFourPrimaryFloor0070.cuts ++ CloudFourPrimaryFloor0071.cuts ++ CloudFourPrimaryFloor0072.cuts ++ CloudFourPrimaryFloor0073.cuts ++ CloudFourPrimaryFloor0074.cuts ++ CloudFourPrimaryFloor0075.cuts ++ CloudFourPrimaryFloor0076.cuts ++ CloudFourPrimaryFloor0077.cuts ++ CloudFourPrimaryFloor0078.cuts ++ CloudFourPrimaryFloor0079.cuts ++ CloudFourPrimaryFloor0080.cuts ++ CloudFourPrimaryFloor0081.cuts ++ CloudFourPrimaryFloor0082.cuts ++ CloudFourPrimaryFloor0083.cuts ++ CloudFourPrimaryFloor0084.cuts ++ CloudFourPrimaryFloor0085.cuts ++ CloudFourPrimaryFloor0086.cuts ++ CloudFourPrimaryFloor0087.cuts ++ CloudFourPrimaryFloor0088.cuts ++ CloudFourPrimaryFloor0089.cuts ++ CloudFourPrimaryFloor0090.cuts ++ CloudFourPrimaryFloor0091.cuts ++ CloudFourPrimaryFloor0092.cuts ++ CloudFourPrimaryFloor0093.cuts ++ CloudFourPrimaryFloor0094.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryFloor0047.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0048.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0049.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0050.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0051.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0052.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0053.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0054.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0055.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0056.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0057.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0058.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0059.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0060.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0061.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0062.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0063.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0064.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0065.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0066.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0067.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0068.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0069.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0070.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0071.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0072.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0073.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0074.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0075.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0076.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0077.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0078.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0079.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0080.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0081.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0082.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0083.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0084.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0085.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0086.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0087.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0088.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0089.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0090.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0091.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0092.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0093.covers (CloudFourPrimaryFloor0094.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0006
