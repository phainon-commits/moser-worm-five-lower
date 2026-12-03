import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryFloor0191
import Dec03.CloudFourPrimaryFloor0192
import Dec03.CloudFourPrimaryFloor0193
import Dec03.CloudFourPrimaryFloor0194
import Dec03.CloudFourPrimaryFloor0195
import Dec03.CloudFourPrimaryFloor0196
import Dec03.CloudFourPrimaryFloor0197
import Dec03.CloudFourPrimaryFloor0198
import Dec03.CloudFourPrimaryFloor0199
import Dec03.CloudFourPrimaryFloor0200
import Dec03.CloudFourPrimaryFloor0201
import Dec03.CloudFourPrimaryFloor0202
import Dec03.CloudFourPrimaryFloor0203
import Dec03.CloudFourPrimaryFloor0204
import Dec03.CloudFourPrimaryFloor0205
import Dec03.CloudFourPrimaryFloor0206
import Dec03.CloudFourPrimaryFloor0207
import Dec03.CloudFourPrimaryFloor0208
import Dec03.CloudFourPrimaryFloor0209
import Dec03.CloudFourPrimaryFloor0210
import Dec03.CloudFourPrimaryFloor0211
import Dec03.CloudFourPrimaryFloor0212
import Dec03.CloudFourPrimaryFloor0213
import Dec03.CloudFourPrimaryFloor0214
import Dec03.CloudFourPrimaryFloor0215
import Dec03.CloudFourPrimaryFloor0216
import Dec03.CloudFourPrimaryFloor0217
import Dec03.CloudFourPrimaryFloor0218
import Dec03.CloudFourPrimaryFloor0219
import Dec03.CloudFourPrimaryFloor0220
import Dec03.CloudFourPrimaryFloor0221
import Dec03.CloudFourPrimaryFloor0222
import Dec03.CloudFourPrimaryFloor0223
import Dec03.CloudFourPrimaryFloor0224
import Dec03.CloudFourPrimaryFloor0225
import Dec03.CloudFourPrimaryFloor0226
import Dec03.CloudFourPrimaryFloor0227
import Dec03.CloudFourPrimaryFloor0228
import Dec03.CloudFourPrimaryFloor0229
import Dec03.CloudFourPrimaryFloor0230
import Dec03.CloudFourPrimaryFloor0231
import Dec03.CloudFourPrimaryFloor0232
import Dec03.CloudFourPrimaryFloor0233
import Dec03.CloudFourPrimaryFloor0234
import Dec03.CloudFourPrimaryFloor0235
import Dec03.CloudFourPrimaryFloor0236
import Dec03.CloudFourPrimaryFloor0237
import Dec03.CloudFourPrimaryFloor0238
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0009
def cuts : List Cut := CloudFourPrimaryFloor0191.cuts ++ CloudFourPrimaryFloor0192.cuts ++ CloudFourPrimaryFloor0193.cuts ++ CloudFourPrimaryFloor0194.cuts ++ CloudFourPrimaryFloor0195.cuts ++ CloudFourPrimaryFloor0196.cuts ++ CloudFourPrimaryFloor0197.cuts ++ CloudFourPrimaryFloor0198.cuts ++ CloudFourPrimaryFloor0199.cuts ++ CloudFourPrimaryFloor0200.cuts ++ CloudFourPrimaryFloor0201.cuts ++ CloudFourPrimaryFloor0202.cuts ++ CloudFourPrimaryFloor0203.cuts ++ CloudFourPrimaryFloor0204.cuts ++ CloudFourPrimaryFloor0205.cuts ++ CloudFourPrimaryFloor0206.cuts ++ CloudFourPrimaryFloor0207.cuts ++ CloudFourPrimaryFloor0208.cuts ++ CloudFourPrimaryFloor0209.cuts ++ CloudFourPrimaryFloor0210.cuts ++ CloudFourPrimaryFloor0211.cuts ++ CloudFourPrimaryFloor0212.cuts ++ CloudFourPrimaryFloor0213.cuts ++ CloudFourPrimaryFloor0214.cuts ++ CloudFourPrimaryFloor0215.cuts ++ CloudFourPrimaryFloor0216.cuts ++ CloudFourPrimaryFloor0217.cuts ++ CloudFourPrimaryFloor0218.cuts ++ CloudFourPrimaryFloor0219.cuts ++ CloudFourPrimaryFloor0220.cuts ++ CloudFourPrimaryFloor0221.cuts ++ CloudFourPrimaryFloor0222.cuts ++ CloudFourPrimaryFloor0223.cuts ++ CloudFourPrimaryFloor0224.cuts ++ CloudFourPrimaryFloor0225.cuts ++ CloudFourPrimaryFloor0226.cuts ++ CloudFourPrimaryFloor0227.cuts ++ CloudFourPrimaryFloor0228.cuts ++ CloudFourPrimaryFloor0229.cuts ++ CloudFourPrimaryFloor0230.cuts ++ CloudFourPrimaryFloor0231.cuts ++ CloudFourPrimaryFloor0232.cuts ++ CloudFourPrimaryFloor0233.cuts ++ CloudFourPrimaryFloor0234.cuts ++ CloudFourPrimaryFloor0235.cuts ++ CloudFourPrimaryFloor0236.cuts ++ CloudFourPrimaryFloor0237.cuts ++ CloudFourPrimaryFloor0238.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryFloor0191.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0192.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0193.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0194.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0195.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0196.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0197.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0198.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0199.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0200.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0201.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0202.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0203.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0204.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0205.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0206.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0207.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0208.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0209.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0210.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0211.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0212.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0213.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0214.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0215.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0216.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0217.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0218.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0219.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0220.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0221.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0222.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0223.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0224.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0225.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0226.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0227.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0228.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0229.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0230.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0231.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0232.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0233.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0234.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0235.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0236.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0237.covers (CloudFourPrimaryFloor0238.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0009
