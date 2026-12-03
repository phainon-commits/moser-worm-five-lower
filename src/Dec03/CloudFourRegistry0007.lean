import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryFloor0095
import Dec03.CloudFourPrimaryFloor0096
import Dec03.CloudFourPrimaryFloor0097
import Dec03.CloudFourPrimaryFloor0098
import Dec03.CloudFourPrimaryFloor0099
import Dec03.CloudFourPrimaryFloor0100
import Dec03.CloudFourPrimaryFloor0101
import Dec03.CloudFourPrimaryFloor0102
import Dec03.CloudFourPrimaryFloor0103
import Dec03.CloudFourPrimaryFloor0104
import Dec03.CloudFourPrimaryFloor0105
import Dec03.CloudFourPrimaryFloor0106
import Dec03.CloudFourPrimaryFloor0107
import Dec03.CloudFourPrimaryFloor0108
import Dec03.CloudFourPrimaryFloor0109
import Dec03.CloudFourPrimaryFloor0110
import Dec03.CloudFourPrimaryFloor0111
import Dec03.CloudFourPrimaryFloor0112
import Dec03.CloudFourPrimaryFloor0113
import Dec03.CloudFourPrimaryFloor0114
import Dec03.CloudFourPrimaryFloor0115
import Dec03.CloudFourPrimaryFloor0116
import Dec03.CloudFourPrimaryFloor0117
import Dec03.CloudFourPrimaryFloor0118
import Dec03.CloudFourPrimaryFloor0119
import Dec03.CloudFourPrimaryFloor0120
import Dec03.CloudFourPrimaryFloor0121
import Dec03.CloudFourPrimaryFloor0122
import Dec03.CloudFourPrimaryFloor0123
import Dec03.CloudFourPrimaryFloor0124
import Dec03.CloudFourPrimaryFloor0125
import Dec03.CloudFourPrimaryFloor0126
import Dec03.CloudFourPrimaryFloor0127
import Dec03.CloudFourPrimaryFloor0128
import Dec03.CloudFourPrimaryFloor0129
import Dec03.CloudFourPrimaryFloor0130
import Dec03.CloudFourPrimaryFloor0131
import Dec03.CloudFourPrimaryFloor0132
import Dec03.CloudFourPrimaryFloor0133
import Dec03.CloudFourPrimaryFloor0134
import Dec03.CloudFourPrimaryFloor0135
import Dec03.CloudFourPrimaryFloor0136
import Dec03.CloudFourPrimaryFloor0137
import Dec03.CloudFourPrimaryFloor0138
import Dec03.CloudFourPrimaryFloor0139
import Dec03.CloudFourPrimaryFloor0140
import Dec03.CloudFourPrimaryFloor0141
import Dec03.CloudFourPrimaryFloor0142
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0007
def cuts : List Cut := CloudFourPrimaryFloor0095.cuts ++ CloudFourPrimaryFloor0096.cuts ++ CloudFourPrimaryFloor0097.cuts ++ CloudFourPrimaryFloor0098.cuts ++ CloudFourPrimaryFloor0099.cuts ++ CloudFourPrimaryFloor0100.cuts ++ CloudFourPrimaryFloor0101.cuts ++ CloudFourPrimaryFloor0102.cuts ++ CloudFourPrimaryFloor0103.cuts ++ CloudFourPrimaryFloor0104.cuts ++ CloudFourPrimaryFloor0105.cuts ++ CloudFourPrimaryFloor0106.cuts ++ CloudFourPrimaryFloor0107.cuts ++ CloudFourPrimaryFloor0108.cuts ++ CloudFourPrimaryFloor0109.cuts ++ CloudFourPrimaryFloor0110.cuts ++ CloudFourPrimaryFloor0111.cuts ++ CloudFourPrimaryFloor0112.cuts ++ CloudFourPrimaryFloor0113.cuts ++ CloudFourPrimaryFloor0114.cuts ++ CloudFourPrimaryFloor0115.cuts ++ CloudFourPrimaryFloor0116.cuts ++ CloudFourPrimaryFloor0117.cuts ++ CloudFourPrimaryFloor0118.cuts ++ CloudFourPrimaryFloor0119.cuts ++ CloudFourPrimaryFloor0120.cuts ++ CloudFourPrimaryFloor0121.cuts ++ CloudFourPrimaryFloor0122.cuts ++ CloudFourPrimaryFloor0123.cuts ++ CloudFourPrimaryFloor0124.cuts ++ CloudFourPrimaryFloor0125.cuts ++ CloudFourPrimaryFloor0126.cuts ++ CloudFourPrimaryFloor0127.cuts ++ CloudFourPrimaryFloor0128.cuts ++ CloudFourPrimaryFloor0129.cuts ++ CloudFourPrimaryFloor0130.cuts ++ CloudFourPrimaryFloor0131.cuts ++ CloudFourPrimaryFloor0132.cuts ++ CloudFourPrimaryFloor0133.cuts ++ CloudFourPrimaryFloor0134.cuts ++ CloudFourPrimaryFloor0135.cuts ++ CloudFourPrimaryFloor0136.cuts ++ CloudFourPrimaryFloor0137.cuts ++ CloudFourPrimaryFloor0138.cuts ++ CloudFourPrimaryFloor0139.cuts ++ CloudFourPrimaryFloor0140.cuts ++ CloudFourPrimaryFloor0141.cuts ++ CloudFourPrimaryFloor0142.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryFloor0095.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0096.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0097.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0098.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0099.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0100.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0101.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0102.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0103.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0104.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0105.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0106.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0107.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0108.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0109.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0110.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0111.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0112.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0113.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0114.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0115.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0116.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0117.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0118.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0119.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0120.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0121.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0122.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0123.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0124.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0125.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0126.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0127.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0128.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0129.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0130.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0131.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0132.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0133.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0134.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0135.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0136.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0137.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0138.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0139.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0140.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0141.covers (CloudFourPrimaryFloor0142.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0007
