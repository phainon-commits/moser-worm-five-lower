import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree23200
import Dec03.CloudFourTree23201
import Dec03.CloudFourTree23202
import Dec03.CloudFourTree37060
import Dec03.CloudFourTree23203
import Dec03.CloudFourTree23204
import Dec03.CloudFourTree23205
import Dec03.CloudFourTree23207
import Dec03.CloudFourTree23208
import Dec03.CloudFourTree23209
import Dec03.CloudFourTree23210
import Dec03.CloudFourTree23214
import Dec03.CloudFourTree23215
import Dec03.CloudFourTree23216
import Dec03.CloudFourTree37069
import Dec03.CloudFourTree37074
import Dec03.CloudFourTree23229
import Dec03.CloudFourTree23231
import Dec03.CloudFourTree23232
import Dec03.CloudFourTree23233
import Dec03.CloudFourTree23234
import Dec03.CloudFourTree23235
import Dec03.CloudFourTree23236
import Dec03.CloudFourTree23237
import Dec03.CloudFourTree23241
import Dec03.CloudFourTree23242
import Dec03.CloudFourTree23244
import Dec03.CloudFourTree37080
import Dec03.CloudFourTree23246
import Dec03.CloudFourTree23249
import Dec03.CloudFourTree23253
import Dec03.CloudFourTree23254
import Dec03.CloudFourTree23255
import Dec03.CloudFourTree23256
import Dec03.CloudFourTree23264
import Dec03.CloudFourTree23265
import Dec03.CloudFourTree23267
import Dec03.CloudFourTree23268
import Dec03.CloudFourTree23269
import Dec03.CloudFourTree23270
import Dec03.CloudFourTree23272
import Dec03.CloudFourTree23279
import Dec03.CloudFourTree23280
import Dec03.CloudFourTree23281
import Dec03.CloudFourTree23282
import Dec03.CloudFourTree23283
import Dec03.CloudFourTree23289
import Dec03.CloudFourTree23295
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0072
def cuts : List Cut := CloudFourTree23200.cuts ++ CloudFourTree23201.cuts ++ CloudFourTree23202.cuts ++ CloudFourTree37060.cuts ++ CloudFourTree23203.cuts ++ CloudFourTree23204.cuts ++ CloudFourTree23205.cuts ++ CloudFourTree23207.cuts ++ CloudFourTree23208.cuts ++ CloudFourTree23209.cuts ++ CloudFourTree23210.cuts ++ CloudFourTree23214.cuts ++ CloudFourTree23215.cuts ++ CloudFourTree23216.cuts ++ CloudFourTree37069.cuts ++ CloudFourTree37074.cuts ++ CloudFourTree23229.cuts ++ CloudFourTree23231.cuts ++ CloudFourTree23232.cuts ++ CloudFourTree23233.cuts ++ CloudFourTree23234.cuts ++ CloudFourTree23235.cuts ++ CloudFourTree23236.cuts ++ CloudFourTree23237.cuts ++ CloudFourTree23241.cuts ++ CloudFourTree23242.cuts ++ CloudFourTree23244.cuts ++ CloudFourTree37080.cuts ++ CloudFourTree23246.cuts ++ CloudFourTree23249.cuts ++ CloudFourTree23253.cuts ++ CloudFourTree23254.cuts ++ CloudFourTree23255.cuts ++ CloudFourTree23256.cuts ++ CloudFourTree23264.cuts ++ CloudFourTree23265.cuts ++ CloudFourTree23267.cuts ++ CloudFourTree23268.cuts ++ CloudFourTree23269.cuts ++ CloudFourTree23270.cuts ++ CloudFourTree23272.cuts ++ CloudFourTree23279.cuts ++ CloudFourTree23280.cuts ++ CloudFourTree23281.cuts ++ CloudFourTree23282.cuts ++ CloudFourTree23283.cuts ++ CloudFourTree23289.cuts ++ CloudFourTree23295.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree23200.covers (CloudFourRegistrySupport.append CloudFourTree23201.covers (CloudFourRegistrySupport.append CloudFourTree23202.covers (CloudFourRegistrySupport.append CloudFourTree37060.covers (CloudFourRegistrySupport.append CloudFourTree23203.covers (CloudFourRegistrySupport.append CloudFourTree23204.covers (CloudFourRegistrySupport.append CloudFourTree23205.covers (CloudFourRegistrySupport.append CloudFourTree23207.covers (CloudFourRegistrySupport.append CloudFourTree23208.covers (CloudFourRegistrySupport.append CloudFourTree23209.covers (CloudFourRegistrySupport.append CloudFourTree23210.covers (CloudFourRegistrySupport.append CloudFourTree23214.covers (CloudFourRegistrySupport.append CloudFourTree23215.covers (CloudFourRegistrySupport.append CloudFourTree23216.covers (CloudFourRegistrySupport.append CloudFourTree37069.covers (CloudFourRegistrySupport.append CloudFourTree37074.covers (CloudFourRegistrySupport.append CloudFourTree23229.covers (CloudFourRegistrySupport.append CloudFourTree23231.covers (CloudFourRegistrySupport.append CloudFourTree23232.covers (CloudFourRegistrySupport.append CloudFourTree23233.covers (CloudFourRegistrySupport.append CloudFourTree23234.covers (CloudFourRegistrySupport.append CloudFourTree23235.covers (CloudFourRegistrySupport.append CloudFourTree23236.covers (CloudFourRegistrySupport.append CloudFourTree23237.covers (CloudFourRegistrySupport.append CloudFourTree23241.covers (CloudFourRegistrySupport.append CloudFourTree23242.covers (CloudFourRegistrySupport.append CloudFourTree23244.covers (CloudFourRegistrySupport.append CloudFourTree37080.covers (CloudFourRegistrySupport.append CloudFourTree23246.covers (CloudFourRegistrySupport.append CloudFourTree23249.covers (CloudFourRegistrySupport.append CloudFourTree23253.covers (CloudFourRegistrySupport.append CloudFourTree23254.covers (CloudFourRegistrySupport.append CloudFourTree23255.covers (CloudFourRegistrySupport.append CloudFourTree23256.covers (CloudFourRegistrySupport.append CloudFourTree23264.covers (CloudFourRegistrySupport.append CloudFourTree23265.covers (CloudFourRegistrySupport.append CloudFourTree23267.covers (CloudFourRegistrySupport.append CloudFourTree23268.covers (CloudFourRegistrySupport.append CloudFourTree23269.covers (CloudFourRegistrySupport.append CloudFourTree23270.covers (CloudFourRegistrySupport.append CloudFourTree23272.covers (CloudFourRegistrySupport.append CloudFourTree23279.covers (CloudFourRegistrySupport.append CloudFourTree23280.covers (CloudFourRegistrySupport.append CloudFourTree23281.covers (CloudFourRegistrySupport.append CloudFourTree23282.covers (CloudFourRegistrySupport.append CloudFourTree23283.covers (CloudFourRegistrySupport.append CloudFourTree23289.covers (CloudFourTree23295.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0072
