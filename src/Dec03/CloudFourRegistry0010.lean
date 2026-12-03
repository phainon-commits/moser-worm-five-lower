import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourPrimaryFloor0239
import Dec03.CloudFourPrimaryFloor0240
import Dec03.CloudFourPrimaryFloor0241
import Dec03.CloudFourPrimaryFloor0242
import Dec03.CloudFourPrimaryFloor0243
import Dec03.CloudFourPrimaryFloor0244
import Dec03.CloudFourPrimaryFloor0245
import Dec03.CloudFourPrimaryFloor0246
import Dec03.CloudFourPrimaryFloor0247
import Dec03.CloudFourPrimaryFloor0248
import Dec03.CloudFourPrimaryFloor0249
import Dec03.CloudFourPrimaryFloor0250
import Dec03.CloudFourPrimaryFloor0251
import Dec03.CloudFourPrimaryFloor0252
import Dec03.CloudFourPrimaryFloor0253
import Dec03.CloudFourPrimaryFloor0254
import Dec03.CloudFourPrimaryFloor0255
import Dec03.CloudFourPrimaryFloor0256
import Dec03.CloudFourPrimaryFloor0257
import Dec03.CloudFourPrimaryFloor0258
import Dec03.CloudFourPrimaryFloor0259
import Dec03.CloudFourPrimaryFloor0260
import Dec03.CloudFourPrimaryFloor0261
import Dec03.CloudFourPrimaryFloor0262
import Dec03.CloudFourPrimaryFloor0263
import Dec03.CloudFourPrimaryFloor0264
import Dec03.CloudFourPrimaryFloor0265
import Dec03.CloudFourPrimaryFloor0266
import Dec03.CloudFourPrimaryFloor0267
import Dec03.CloudFourPrimaryFloor0268
import Dec03.CloudFourPrimaryFloor0269
import Dec03.CloudFourPrimaryFloor0270
import Dec03.CloudFourPrimaryFloor0271
import Dec03.CloudFourPrimaryFloor0272
import Dec03.CloudFourPrimaryFloor0273
import Dec03.CloudFourPrimaryFloor0274
import Dec03.CloudFourPrimaryFloor0275
import Dec03.CloudFourPrimaryFloor0276
import Dec03.CloudFourPrimaryFloor0277
import Dec03.CloudFourPrimaryFloor0278
import Dec03.CloudFourPrimaryFloor0279
import Dec03.CloudFourPrimaryFloor0280
import Dec03.CloudFourPrimaryFloor0281
import Dec03.CloudFourPrimaryFloor0282
import Dec03.CloudFourPrimaryOrdinary0000
import Dec03.CloudFourPrimaryOrdinary0001
import Dec03.CloudFourPrimaryOrdinary0002
import Dec03.CloudFourPrimaryOrdinary0003
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0010
def cuts : List Cut := CloudFourPrimaryFloor0239.cuts ++ CloudFourPrimaryFloor0240.cuts ++ CloudFourPrimaryFloor0241.cuts ++ CloudFourPrimaryFloor0242.cuts ++ CloudFourPrimaryFloor0243.cuts ++ CloudFourPrimaryFloor0244.cuts ++ CloudFourPrimaryFloor0245.cuts ++ CloudFourPrimaryFloor0246.cuts ++ CloudFourPrimaryFloor0247.cuts ++ CloudFourPrimaryFloor0248.cuts ++ CloudFourPrimaryFloor0249.cuts ++ CloudFourPrimaryFloor0250.cuts ++ CloudFourPrimaryFloor0251.cuts ++ CloudFourPrimaryFloor0252.cuts ++ CloudFourPrimaryFloor0253.cuts ++ CloudFourPrimaryFloor0254.cuts ++ CloudFourPrimaryFloor0255.cuts ++ CloudFourPrimaryFloor0256.cuts ++ CloudFourPrimaryFloor0257.cuts ++ CloudFourPrimaryFloor0258.cuts ++ CloudFourPrimaryFloor0259.cuts ++ CloudFourPrimaryFloor0260.cuts ++ CloudFourPrimaryFloor0261.cuts ++ CloudFourPrimaryFloor0262.cuts ++ CloudFourPrimaryFloor0263.cuts ++ CloudFourPrimaryFloor0264.cuts ++ CloudFourPrimaryFloor0265.cuts ++ CloudFourPrimaryFloor0266.cuts ++ CloudFourPrimaryFloor0267.cuts ++ CloudFourPrimaryFloor0268.cuts ++ CloudFourPrimaryFloor0269.cuts ++ CloudFourPrimaryFloor0270.cuts ++ CloudFourPrimaryFloor0271.cuts ++ CloudFourPrimaryFloor0272.cuts ++ CloudFourPrimaryFloor0273.cuts ++ CloudFourPrimaryFloor0274.cuts ++ CloudFourPrimaryFloor0275.cuts ++ CloudFourPrimaryFloor0276.cuts ++ CloudFourPrimaryFloor0277.cuts ++ CloudFourPrimaryFloor0278.cuts ++ CloudFourPrimaryFloor0279.cuts ++ CloudFourPrimaryFloor0280.cuts ++ CloudFourPrimaryFloor0281.cuts ++ CloudFourPrimaryFloor0282.cuts ++ CloudFourPrimaryOrdinary0000.cuts ++ CloudFourPrimaryOrdinary0001.cuts ++ CloudFourPrimaryOrdinary0002.cuts ++ CloudFourPrimaryOrdinary0003.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourPrimaryFloor0239.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0240.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0241.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0242.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0243.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0244.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0245.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0246.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0247.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0248.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0249.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0250.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0251.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0252.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0253.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0254.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0255.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0256.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0257.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0258.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0259.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0260.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0261.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0262.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0263.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0264.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0265.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0266.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0267.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0268.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0269.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0270.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0271.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0272.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0273.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0274.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0275.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0276.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0277.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0278.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0279.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0280.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0281.covers (CloudFourRegistrySupport.append CloudFourPrimaryFloor0282.covers (CloudFourRegistrySupport.append CloudFourPrimaryOrdinary0000.covers (CloudFourRegistrySupport.append CloudFourPrimaryOrdinary0001.covers (CloudFourRegistrySupport.append CloudFourPrimaryOrdinary0002.covers (CloudFourPrimaryOrdinary0003.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0010
