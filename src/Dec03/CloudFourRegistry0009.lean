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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourPrimaryFloor0191.covers) CloudFourPrimaryFloor0192.covers) CloudFourPrimaryFloor0193.covers) CloudFourPrimaryFloor0194.covers) CloudFourPrimaryFloor0195.covers) CloudFourPrimaryFloor0196.covers) CloudFourPrimaryFloor0197.covers) CloudFourPrimaryFloor0198.covers) CloudFourPrimaryFloor0199.covers) CloudFourPrimaryFloor0200.covers) CloudFourPrimaryFloor0201.covers) CloudFourPrimaryFloor0202.covers) CloudFourPrimaryFloor0203.covers) CloudFourPrimaryFloor0204.covers) CloudFourPrimaryFloor0205.covers) CloudFourPrimaryFloor0206.covers) CloudFourPrimaryFloor0207.covers) CloudFourPrimaryFloor0208.covers) CloudFourPrimaryFloor0209.covers) CloudFourPrimaryFloor0210.covers) CloudFourPrimaryFloor0211.covers) CloudFourPrimaryFloor0212.covers) CloudFourPrimaryFloor0213.covers) CloudFourPrimaryFloor0214.covers) CloudFourPrimaryFloor0215.covers) CloudFourPrimaryFloor0216.covers) CloudFourPrimaryFloor0217.covers) CloudFourPrimaryFloor0218.covers) CloudFourPrimaryFloor0219.covers) CloudFourPrimaryFloor0220.covers) CloudFourPrimaryFloor0221.covers) CloudFourPrimaryFloor0222.covers) CloudFourPrimaryFloor0223.covers) CloudFourPrimaryFloor0224.covers) CloudFourPrimaryFloor0225.covers) CloudFourPrimaryFloor0226.covers) CloudFourPrimaryFloor0227.covers) CloudFourPrimaryFloor0228.covers) CloudFourPrimaryFloor0229.covers) CloudFourPrimaryFloor0230.covers) CloudFourPrimaryFloor0231.covers) CloudFourPrimaryFloor0232.covers) CloudFourPrimaryFloor0233.covers) CloudFourPrimaryFloor0234.covers) CloudFourPrimaryFloor0235.covers) CloudFourPrimaryFloor0236.covers) CloudFourPrimaryFloor0237.covers) CloudFourPrimaryFloor0238.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0009
