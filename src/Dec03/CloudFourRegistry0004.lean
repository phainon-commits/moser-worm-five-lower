import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryCorner0192
import Dec03.CloudFourPrimaryCorner0193
import Dec03.CloudFourPrimaryCorner0194
import Dec03.CloudFourPrimaryCorner0195
import Dec03.CloudFourPrimaryCorner0196
import Dec03.CloudFourPrimaryCorner0197
import Dec03.CloudFourPrimaryCorner0198
import Dec03.CloudFourPrimaryCorner0199
import Dec03.CloudFourPrimaryCorner0200
import Dec03.CloudFourPrimaryCorner0201
import Dec03.CloudFourPrimaryCorner0202
import Dec03.CloudFourPrimaryCorner0203
import Dec03.CloudFourPrimaryCorner0204
import Dec03.CloudFourPrimaryCorner0205
import Dec03.CloudFourPrimaryCorner0206
import Dec03.CloudFourPrimaryCorner0207
import Dec03.CloudFourPrimaryCorner0208
import Dec03.CloudFourPrimaryCorner0209
import Dec03.CloudFourPrimaryCorner0210
import Dec03.CloudFourPrimaryCorner0211
import Dec03.CloudFourPrimaryCorner0212
import Dec03.CloudFourPrimaryCorner0213
import Dec03.CloudFourPrimaryCorner0214
import Dec03.CloudFourPrimaryCorner0215
import Dec03.CloudFourPrimaryCorner0216
import Dec03.CloudFourPrimaryCorner0217
import Dec03.CloudFourPrimaryCorner0218
import Dec03.CloudFourPrimaryCorner0219
import Dec03.CloudFourPrimaryCorner0220
import Dec03.CloudFourPrimaryCorner0221
import Dec03.CloudFourPrimaryCorner0222
import Dec03.CloudFourPrimaryCorner0223
import Dec03.CloudFourPrimaryCorner0224
import Dec03.CloudFourPrimaryCorner0225
import Dec03.CloudFourPrimaryCorner0226
import Dec03.CloudFourPrimaryCorner0227
import Dec03.CloudFourPrimaryCorner0228
import Dec03.CloudFourPrimaryCorner0229
import Dec03.CloudFourPrimaryCorner0230
import Dec03.CloudFourPrimaryCorner0231
import Dec03.CloudFourPrimaryCorner0232
import Dec03.CloudFourPrimaryCorner0233
import Dec03.CloudFourPrimaryCorner0234
import Dec03.CloudFourPrimaryFast0000
import Dec03.CloudFourPrimaryFast0001
import Dec03.CloudFourPrimaryFast0002
import Dec03.CloudFourPrimaryFast0003
import Dec03.CloudFourPrimaryFast0004
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0004
def cuts : List Cut := CloudFourPrimaryCorner0192.cuts ++ CloudFourPrimaryCorner0193.cuts ++ CloudFourPrimaryCorner0194.cuts ++ CloudFourPrimaryCorner0195.cuts ++ CloudFourPrimaryCorner0196.cuts ++ CloudFourPrimaryCorner0197.cuts ++ CloudFourPrimaryCorner0198.cuts ++ CloudFourPrimaryCorner0199.cuts ++ CloudFourPrimaryCorner0200.cuts ++ CloudFourPrimaryCorner0201.cuts ++ CloudFourPrimaryCorner0202.cuts ++ CloudFourPrimaryCorner0203.cuts ++ CloudFourPrimaryCorner0204.cuts ++ CloudFourPrimaryCorner0205.cuts ++ CloudFourPrimaryCorner0206.cuts ++ CloudFourPrimaryCorner0207.cuts ++ CloudFourPrimaryCorner0208.cuts ++ CloudFourPrimaryCorner0209.cuts ++ CloudFourPrimaryCorner0210.cuts ++ CloudFourPrimaryCorner0211.cuts ++ CloudFourPrimaryCorner0212.cuts ++ CloudFourPrimaryCorner0213.cuts ++ CloudFourPrimaryCorner0214.cuts ++ CloudFourPrimaryCorner0215.cuts ++ CloudFourPrimaryCorner0216.cuts ++ CloudFourPrimaryCorner0217.cuts ++ CloudFourPrimaryCorner0218.cuts ++ CloudFourPrimaryCorner0219.cuts ++ CloudFourPrimaryCorner0220.cuts ++ CloudFourPrimaryCorner0221.cuts ++ CloudFourPrimaryCorner0222.cuts ++ CloudFourPrimaryCorner0223.cuts ++ CloudFourPrimaryCorner0224.cuts ++ CloudFourPrimaryCorner0225.cuts ++ CloudFourPrimaryCorner0226.cuts ++ CloudFourPrimaryCorner0227.cuts ++ CloudFourPrimaryCorner0228.cuts ++ CloudFourPrimaryCorner0229.cuts ++ CloudFourPrimaryCorner0230.cuts ++ CloudFourPrimaryCorner0231.cuts ++ CloudFourPrimaryCorner0232.cuts ++ CloudFourPrimaryCorner0233.cuts ++ CloudFourPrimaryCorner0234.cuts ++ CloudFourPrimaryFast0000.cuts ++ CloudFourPrimaryFast0001.cuts ++ CloudFourPrimaryFast0002.cuts ++ CloudFourPrimaryFast0003.cuts ++ CloudFourPrimaryFast0004.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryCorner0192.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0193.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0194.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0195.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0196.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0197.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0198.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0199.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0200.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0201.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0202.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0203.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0204.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0205.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0206.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0207.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0208.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0209.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0210.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0211.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0212.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0213.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0214.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0215.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0216.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0217.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0218.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0219.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0220.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0221.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0222.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0223.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0224.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0225.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0226.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0227.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0228.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0229.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0230.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0231.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0232.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0233.covers (CloudFourRegistrySupport.append CloudFourPrimaryCorner0234.covers (CloudFourRegistrySupport.append CloudFourPrimaryFast0000.covers (CloudFourRegistrySupport.append CloudFourPrimaryFast0001.covers (CloudFourRegistrySupport.append CloudFourPrimaryFast0002.covers (CloudFourRegistrySupport.append CloudFourPrimaryFast0003.covers (CloudFourPrimaryFast0004.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0004
