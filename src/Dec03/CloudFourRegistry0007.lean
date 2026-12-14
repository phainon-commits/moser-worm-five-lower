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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourPrimaryFloor0095.covers) CloudFourPrimaryFloor0096.covers) CloudFourPrimaryFloor0097.covers) CloudFourPrimaryFloor0098.covers) CloudFourPrimaryFloor0099.covers) CloudFourPrimaryFloor0100.covers) CloudFourPrimaryFloor0101.covers) CloudFourPrimaryFloor0102.covers) CloudFourPrimaryFloor0103.covers) CloudFourPrimaryFloor0104.covers) CloudFourPrimaryFloor0105.covers) CloudFourPrimaryFloor0106.covers) CloudFourPrimaryFloor0107.covers) CloudFourPrimaryFloor0108.covers) CloudFourPrimaryFloor0109.covers) CloudFourPrimaryFloor0110.covers) CloudFourPrimaryFloor0111.covers) CloudFourPrimaryFloor0112.covers) CloudFourPrimaryFloor0113.covers) CloudFourPrimaryFloor0114.covers) CloudFourPrimaryFloor0115.covers) CloudFourPrimaryFloor0116.covers) CloudFourPrimaryFloor0117.covers) CloudFourPrimaryFloor0118.covers) CloudFourPrimaryFloor0119.covers) CloudFourPrimaryFloor0120.covers) CloudFourPrimaryFloor0121.covers) CloudFourPrimaryFloor0122.covers) CloudFourPrimaryFloor0123.covers) CloudFourPrimaryFloor0124.covers) CloudFourPrimaryFloor0125.covers) CloudFourPrimaryFloor0126.covers) CloudFourPrimaryFloor0127.covers) CloudFourPrimaryFloor0128.covers) CloudFourPrimaryFloor0129.covers) CloudFourPrimaryFloor0130.covers) CloudFourPrimaryFloor0131.covers) CloudFourPrimaryFloor0132.covers) CloudFourPrimaryFloor0133.covers) CloudFourPrimaryFloor0134.covers) CloudFourPrimaryFloor0135.covers) CloudFourPrimaryFloor0136.covers) CloudFourPrimaryFloor0137.covers) CloudFourPrimaryFloor0138.covers) CloudFourPrimaryFloor0139.covers) CloudFourPrimaryFloor0140.covers) CloudFourPrimaryFloor0141.covers) CloudFourPrimaryFloor0142.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0007
