import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryFloor0143
import Dec03.CloudFourPrimaryFloor0144
import Dec03.CloudFourPrimaryFloor0145
import Dec03.CloudFourPrimaryFloor0146
import Dec03.CloudFourPrimaryFloor0147
import Dec03.CloudFourPrimaryFloor0148
import Dec03.CloudFourPrimaryFloor0149
import Dec03.CloudFourPrimaryFloor0150
import Dec03.CloudFourPrimaryFloor0151
import Dec03.CloudFourPrimaryFloor0152
import Dec03.CloudFourPrimaryFloor0153
import Dec03.CloudFourPrimaryFloor0154
import Dec03.CloudFourPrimaryFloor0155
import Dec03.CloudFourPrimaryFloor0156
import Dec03.CloudFourPrimaryFloor0157
import Dec03.CloudFourPrimaryFloor0158
import Dec03.CloudFourPrimaryFloor0159
import Dec03.CloudFourPrimaryFloor0160
import Dec03.CloudFourPrimaryFloor0161
import Dec03.CloudFourPrimaryFloor0162
import Dec03.CloudFourPrimaryFloor0163
import Dec03.CloudFourPrimaryFloor0164
import Dec03.CloudFourPrimaryFloor0165
import Dec03.CloudFourPrimaryFloor0166
import Dec03.CloudFourPrimaryFloor0167
import Dec03.CloudFourPrimaryFloor0168
import Dec03.CloudFourPrimaryFloor0169
import Dec03.CloudFourPrimaryFloor0170
import Dec03.CloudFourPrimaryFloor0171
import Dec03.CloudFourPrimaryFloor0172
import Dec03.CloudFourPrimaryFloor0173
import Dec03.CloudFourPrimaryFloor0174
import Dec03.CloudFourPrimaryFloor0175
import Dec03.CloudFourPrimaryFloor0176
import Dec03.CloudFourPrimaryFloor0177
import Dec03.CloudFourPrimaryFloor0178
import Dec03.CloudFourPrimaryFloor0179
import Dec03.CloudFourPrimaryFloor0180
import Dec03.CloudFourPrimaryFloor0181
import Dec03.CloudFourPrimaryFloor0182
import Dec03.CloudFourPrimaryFloor0183
import Dec03.CloudFourPrimaryFloor0184
import Dec03.CloudFourPrimaryFloor0185
import Dec03.CloudFourPrimaryFloor0186
import Dec03.CloudFourPrimaryFloor0187
import Dec03.CloudFourPrimaryFloor0188
import Dec03.CloudFourPrimaryFloor0189
import Dec03.CloudFourPrimaryFloor0190
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0008
def cuts : List Cut := CloudFourPrimaryFloor0143.cuts ++ CloudFourPrimaryFloor0144.cuts ++ CloudFourPrimaryFloor0145.cuts ++ CloudFourPrimaryFloor0146.cuts ++ CloudFourPrimaryFloor0147.cuts ++ CloudFourPrimaryFloor0148.cuts ++ CloudFourPrimaryFloor0149.cuts ++ CloudFourPrimaryFloor0150.cuts ++ CloudFourPrimaryFloor0151.cuts ++ CloudFourPrimaryFloor0152.cuts ++ CloudFourPrimaryFloor0153.cuts ++ CloudFourPrimaryFloor0154.cuts ++ CloudFourPrimaryFloor0155.cuts ++ CloudFourPrimaryFloor0156.cuts ++ CloudFourPrimaryFloor0157.cuts ++ CloudFourPrimaryFloor0158.cuts ++ CloudFourPrimaryFloor0159.cuts ++ CloudFourPrimaryFloor0160.cuts ++ CloudFourPrimaryFloor0161.cuts ++ CloudFourPrimaryFloor0162.cuts ++ CloudFourPrimaryFloor0163.cuts ++ CloudFourPrimaryFloor0164.cuts ++ CloudFourPrimaryFloor0165.cuts ++ CloudFourPrimaryFloor0166.cuts ++ CloudFourPrimaryFloor0167.cuts ++ CloudFourPrimaryFloor0168.cuts ++ CloudFourPrimaryFloor0169.cuts ++ CloudFourPrimaryFloor0170.cuts ++ CloudFourPrimaryFloor0171.cuts ++ CloudFourPrimaryFloor0172.cuts ++ CloudFourPrimaryFloor0173.cuts ++ CloudFourPrimaryFloor0174.cuts ++ CloudFourPrimaryFloor0175.cuts ++ CloudFourPrimaryFloor0176.cuts ++ CloudFourPrimaryFloor0177.cuts ++ CloudFourPrimaryFloor0178.cuts ++ CloudFourPrimaryFloor0179.cuts ++ CloudFourPrimaryFloor0180.cuts ++ CloudFourPrimaryFloor0181.cuts ++ CloudFourPrimaryFloor0182.cuts ++ CloudFourPrimaryFloor0183.cuts ++ CloudFourPrimaryFloor0184.cuts ++ CloudFourPrimaryFloor0185.cuts ++ CloudFourPrimaryFloor0186.cuts ++ CloudFourPrimaryFloor0187.cuts ++ CloudFourPrimaryFloor0188.cuts ++ CloudFourPrimaryFloor0189.cuts ++ CloudFourPrimaryFloor0190.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryFloor0143.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0144.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0145.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0146.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0147.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0148.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0149.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0150.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0151.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0152.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0153.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0154.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0155.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0156.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0157.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0158.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0159.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0160.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0161.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0162.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0163.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0164.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0165.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0166.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0167.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0168.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0169.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0170.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0171.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0172.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0173.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0174.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0175.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0176.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0177.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0178.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0179.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0180.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0181.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0182.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0183.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0184.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0185.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0186.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0187.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0188.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0189.covers (CloudFourPrimaryFloor0190.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0008
