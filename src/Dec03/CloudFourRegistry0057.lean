import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree14336
import Dec03.CloudFourTree14338
import Dec03.CloudFourTree14339
import Dec03.CloudFourTree14340
import Dec03.CloudFourTree14341
import Dec03.CloudFourTree14343
import Dec03.CloudFourTree14346
import Dec03.CloudFourTree14347
import Dec03.CloudFourTree14348
import Dec03.CloudFourTree14349
import Dec03.CloudFourTree14350
import Dec03.CloudFourTree14351
import Dec03.CloudFourTree14353
import Dec03.CloudFourTree14354
import Dec03.CloudFourTree14355
import Dec03.CloudFourTree14357
import Dec03.CloudFourTree14358
import Dec03.CloudFourTree14359
import Dec03.CloudFourTree14360
import Dec03.CloudFourTree14361
import Dec03.CloudFourTree14362
import Dec03.CloudFourTree14365
import Dec03.CloudFourTree14366
import Dec03.CloudFourTree14376
import Dec03.CloudFourTree14377
import Dec03.CloudFourTree14378
import Dec03.CloudFourTree14380
import Dec03.CloudFourTree14381
import Dec03.CloudFourTree14382
import Dec03.CloudFourTree14385
import Dec03.CloudFourTree14387
import Dec03.CloudFourTree14389
import Dec03.CloudFourTree14391
import Dec03.CloudFourTree14392
import Dec03.CloudFourTree14394
import Dec03.CloudFourTree14396
import Dec03.CloudFourTree14397
import Dec03.CloudFourTree14398
import Dec03.CloudFourTree14399
import Dec03.CloudFourTree14400
import Dec03.CloudFourTree14409
import Dec03.CloudFourTree14411
import Dec03.CloudFourTree23435
import Dec03.CloudFourTree23438
import Dec03.CloudFourTree23441
import Dec03.CloudFourTree14299
import Dec03.CloudFourTree14302
import Dec03.CloudFourTree14305
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0057
def cuts : List Cut := CloudFourTree14336.cuts ++ CloudFourTree14338.cuts ++ CloudFourTree14339.cuts ++ CloudFourTree14340.cuts ++ CloudFourTree14341.cuts ++ CloudFourTree14343.cuts ++ CloudFourTree14346.cuts ++ CloudFourTree14347.cuts ++ CloudFourTree14348.cuts ++ CloudFourTree14349.cuts ++ CloudFourTree14350.cuts ++ CloudFourTree14351.cuts ++ CloudFourTree14353.cuts ++ CloudFourTree14354.cuts ++ CloudFourTree14355.cuts ++ CloudFourTree14357.cuts ++ CloudFourTree14358.cuts ++ CloudFourTree14359.cuts ++ CloudFourTree14360.cuts ++ CloudFourTree14361.cuts ++ CloudFourTree14362.cuts ++ CloudFourTree14365.cuts ++ CloudFourTree14366.cuts ++ CloudFourTree14376.cuts ++ CloudFourTree14377.cuts ++ CloudFourTree14378.cuts ++ CloudFourTree14380.cuts ++ CloudFourTree14381.cuts ++ CloudFourTree14382.cuts ++ CloudFourTree14385.cuts ++ CloudFourTree14387.cuts ++ CloudFourTree14389.cuts ++ CloudFourTree14391.cuts ++ CloudFourTree14392.cuts ++ CloudFourTree14394.cuts ++ CloudFourTree14396.cuts ++ CloudFourTree14397.cuts ++ CloudFourTree14398.cuts ++ CloudFourTree14399.cuts ++ CloudFourTree14400.cuts ++ CloudFourTree14409.cuts ++ CloudFourTree14411.cuts ++ CloudFourTree23435.cuts ++ CloudFourTree23438.cuts ++ CloudFourTree23441.cuts ++ CloudFourTree14299.cuts ++ CloudFourTree14302.cuts ++ CloudFourTree14305.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree14336.covers) CloudFourTree14338.covers) CloudFourTree14339.covers) CloudFourTree14340.covers) CloudFourTree14341.covers) CloudFourTree14343.covers) CloudFourTree14346.covers) CloudFourTree14347.covers) CloudFourTree14348.covers) CloudFourTree14349.covers) CloudFourTree14350.covers) CloudFourTree14351.covers) CloudFourTree14353.covers) CloudFourTree14354.covers) CloudFourTree14355.covers) CloudFourTree14357.covers) CloudFourTree14358.covers) CloudFourTree14359.covers) CloudFourTree14360.covers) CloudFourTree14361.covers) CloudFourTree14362.covers) CloudFourTree14365.covers) CloudFourTree14366.covers) CloudFourTree14376.covers) CloudFourTree14377.covers) CloudFourTree14378.covers) CloudFourTree14380.covers) CloudFourTree14381.covers) CloudFourTree14382.covers) CloudFourTree14385.covers) CloudFourTree14387.covers) CloudFourTree14389.covers) CloudFourTree14391.covers) CloudFourTree14392.covers) CloudFourTree14394.covers) CloudFourTree14396.covers) CloudFourTree14397.covers) CloudFourTree14398.covers) CloudFourTree14399.covers) CloudFourTree14400.covers) CloudFourTree14409.covers) CloudFourTree14411.covers) CloudFourTree23435.covers) CloudFourTree23438.covers) CloudFourTree23441.covers) CloudFourTree14299.covers) CloudFourTree14302.covers) CloudFourTree14305.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0057
