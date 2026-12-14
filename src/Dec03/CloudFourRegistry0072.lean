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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree23200.covers) CloudFourTree23201.covers) CloudFourTree23202.covers) CloudFourTree37060.covers) CloudFourTree23203.covers) CloudFourTree23204.covers) CloudFourTree23205.covers) CloudFourTree23207.covers) CloudFourTree23208.covers) CloudFourTree23209.covers) CloudFourTree23210.covers) CloudFourTree23214.covers) CloudFourTree23215.covers) CloudFourTree23216.covers) CloudFourTree37069.covers) CloudFourTree37074.covers) CloudFourTree23229.covers) CloudFourTree23231.covers) CloudFourTree23232.covers) CloudFourTree23233.covers) CloudFourTree23234.covers) CloudFourTree23235.covers) CloudFourTree23236.covers) CloudFourTree23237.covers) CloudFourTree23241.covers) CloudFourTree23242.covers) CloudFourTree23244.covers) CloudFourTree37080.covers) CloudFourTree23246.covers) CloudFourTree23249.covers) CloudFourTree23253.covers) CloudFourTree23254.covers) CloudFourTree23255.covers) CloudFourTree23256.covers) CloudFourTree23264.covers) CloudFourTree23265.covers) CloudFourTree23267.covers) CloudFourTree23268.covers) CloudFourTree23269.covers) CloudFourTree23270.covers) CloudFourTree23272.covers) CloudFourTree23279.covers) CloudFourTree23280.covers) CloudFourTree23281.covers) CloudFourTree23282.covers) CloudFourTree23283.covers) CloudFourTree23289.covers) CloudFourTree23295.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0072
