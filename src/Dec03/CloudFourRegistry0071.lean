import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree23108
import Dec03.CloudFourTree23109
import Dec03.CloudFourTree23110
import Dec03.CloudFourTree23114
import Dec03.CloudFourTree23115
import Dec03.CloudFourTree23116
import Dec03.CloudFourTree23117
import Dec03.CloudFourTree23118
import Dec03.CloudFourTree23119
import Dec03.CloudFourTree23120
import Dec03.CloudFourTree23121
import Dec03.CloudFourTree23122
import Dec03.CloudFourTree23123
import Dec03.CloudFourTree23124
import Dec03.CloudFourTree23127
import Dec03.CloudFourTree23128
import Dec03.CloudFourTree23129
import Dec03.CloudFourTree23130
import Dec03.CloudFourTree23137
import Dec03.CloudFourTree23138
import Dec03.CloudFourTree23139
import Dec03.CloudFourTree23140
import Dec03.CloudFourTree23141
import Dec03.CloudFourTree23142
import Dec03.CloudFourTree23143
import Dec03.CloudFourTree23144
import Dec03.CloudFourTree23148
import Dec03.CloudFourTree23158
import Dec03.CloudFourTree23159
import Dec03.CloudFourTree23160
import Dec03.CloudFourTree23164
import Dec03.CloudFourTree23168
import Dec03.CloudFourTree23169
import Dec03.CloudFourTree23170
import Dec03.CloudFourTree37055
import Dec03.CloudFourTree37056
import Dec03.CloudFourTree37057
import Dec03.CloudFourTree23171
import Dec03.CloudFourTree23175
import Dec03.CloudFourTree23176
import Dec03.CloudFourTree23183
import Dec03.CloudFourTree23187
import Dec03.CloudFourTree23188
import Dec03.CloudFourTree37058
import Dec03.CloudFourTree37059
import Dec03.CloudFourTree23189
import Dec03.CloudFourTree23192
import Dec03.CloudFourTree23199
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0071
def cuts : List Cut := CloudFourTree23108.cuts ++ CloudFourTree23109.cuts ++ CloudFourTree23110.cuts ++ CloudFourTree23114.cuts ++ CloudFourTree23115.cuts ++ CloudFourTree23116.cuts ++ CloudFourTree23117.cuts ++ CloudFourTree23118.cuts ++ CloudFourTree23119.cuts ++ CloudFourTree23120.cuts ++ CloudFourTree23121.cuts ++ CloudFourTree23122.cuts ++ CloudFourTree23123.cuts ++ CloudFourTree23124.cuts ++ CloudFourTree23127.cuts ++ CloudFourTree23128.cuts ++ CloudFourTree23129.cuts ++ CloudFourTree23130.cuts ++ CloudFourTree23137.cuts ++ CloudFourTree23138.cuts ++ CloudFourTree23139.cuts ++ CloudFourTree23140.cuts ++ CloudFourTree23141.cuts ++ CloudFourTree23142.cuts ++ CloudFourTree23143.cuts ++ CloudFourTree23144.cuts ++ CloudFourTree23148.cuts ++ CloudFourTree23158.cuts ++ CloudFourTree23159.cuts ++ CloudFourTree23160.cuts ++ CloudFourTree23164.cuts ++ CloudFourTree23168.cuts ++ CloudFourTree23169.cuts ++ CloudFourTree23170.cuts ++ CloudFourTree37055.cuts ++ CloudFourTree37056.cuts ++ CloudFourTree37057.cuts ++ CloudFourTree23171.cuts ++ CloudFourTree23175.cuts ++ CloudFourTree23176.cuts ++ CloudFourTree23183.cuts ++ CloudFourTree23187.cuts ++ CloudFourTree23188.cuts ++ CloudFourTree37058.cuts ++ CloudFourTree37059.cuts ++ CloudFourTree23189.cuts ++ CloudFourTree23192.cuts ++ CloudFourTree23199.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree23108.covers (CloudFourRegistrySupport.append CloudFourTree23109.covers (CloudFourRegistrySupport.append CloudFourTree23110.covers (CloudFourRegistrySupport.append CloudFourTree23114.covers (CloudFourRegistrySupport.append CloudFourTree23115.covers (CloudFourRegistrySupport.append CloudFourTree23116.covers (CloudFourRegistrySupport.append CloudFourTree23117.covers (CloudFourRegistrySupport.append CloudFourTree23118.covers (CloudFourRegistrySupport.append CloudFourTree23119.covers (CloudFourRegistrySupport.append CloudFourTree23120.covers (CloudFourRegistrySupport.append CloudFourTree23121.covers (CloudFourRegistrySupport.append CloudFourTree23122.covers (CloudFourRegistrySupport.append CloudFourTree23123.covers (CloudFourRegistrySupport.append CloudFourTree23124.covers (CloudFourRegistrySupport.append CloudFourTree23127.covers (CloudFourRegistrySupport.append CloudFourTree23128.covers (CloudFourRegistrySupport.append CloudFourTree23129.covers (CloudFourRegistrySupport.append CloudFourTree23130.covers (CloudFourRegistrySupport.append CloudFourTree23137.covers (CloudFourRegistrySupport.append CloudFourTree23138.covers (CloudFourRegistrySupport.append CloudFourTree23139.covers (CloudFourRegistrySupport.append CloudFourTree23140.covers (CloudFourRegistrySupport.append CloudFourTree23141.covers (CloudFourRegistrySupport.append CloudFourTree23142.covers (CloudFourRegistrySupport.append CloudFourTree23143.covers (CloudFourRegistrySupport.append CloudFourTree23144.covers (CloudFourRegistrySupport.append CloudFourTree23148.covers (CloudFourRegistrySupport.append CloudFourTree23158.covers (CloudFourRegistrySupport.append CloudFourTree23159.covers (CloudFourRegistrySupport.append CloudFourTree23160.covers (CloudFourRegistrySupport.append CloudFourTree23164.covers (CloudFourRegistrySupport.append CloudFourTree23168.covers (CloudFourRegistrySupport.append CloudFourTree23169.covers (CloudFourRegistrySupport.append CloudFourTree23170.covers (CloudFourRegistrySupport.append CloudFourTree37055.covers (CloudFourRegistrySupport.append CloudFourTree37056.covers (CloudFourRegistrySupport.append CloudFourTree37057.covers (CloudFourRegistrySupport.append CloudFourTree23171.covers (CloudFourRegistrySupport.append CloudFourTree23175.covers (CloudFourRegistrySupport.append CloudFourTree23176.covers (CloudFourRegistrySupport.append CloudFourTree23183.covers (CloudFourRegistrySupport.append CloudFourTree23187.covers (CloudFourRegistrySupport.append CloudFourTree23188.covers (CloudFourRegistrySupport.append CloudFourTree37058.covers (CloudFourRegistrySupport.append CloudFourTree37059.covers (CloudFourRegistrySupport.append CloudFourTree23189.covers (CloudFourRegistrySupport.append CloudFourTree23192.covers (CloudFourTree23199.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0071
