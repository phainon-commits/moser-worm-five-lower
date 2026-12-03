import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree21979
import Dec03.CloudFourTree21886
import Dec03.CloudFourTree21887
import Dec03.CloudFourTree14114
import Dec03.CloudFourTree35337
import Dec03.CloudFourTree35394
import Dec03.CloudFourTree35395
import Dec03.CloudFourTree35397
import Dec03.CloudFourTree21889
import Dec03.CloudFourTree35396
import Dec03.CloudFourTree35398
import Dec03.CloudFourTree14116
import Dec03.CloudFourTree35360
import Dec03.CloudFourTree35387
import Dec03.CloudFourTree35351
import Dec03.CloudFourTree21912
import Dec03.CloudFourTree21913
import Dec03.CloudFourTree21914
import Dec03.CloudFourTree35580
import Dec03.CloudFourTree35476
import Dec03.CloudFourTree35477
import Dec03.CloudFourTree35420
import Dec03.CloudFourTree35549
import Dec03.CloudFourTree21897
import Dec03.CloudFourTree14112
import Dec03.CloudFourTree35392
import Dec03.CloudFourTree35393
import Dec03.CloudFourTree35531
import Dec03.CloudFourTree35532
import Dec03.CloudFourTree35533
import Dec03.CloudFourTree35478
import Dec03.CloudFourTree14126
import Dec03.CloudFourTree35480
import Dec03.CloudFourTree35481
import Dec03.CloudFourTree35362
import Dec03.CloudFourTree35363
import Dec03.CloudFourTree35407
import Dec03.CloudFourTree35405
import Dec03.CloudFourTree35406
import Dec03.CloudFourTree21898
import Dec03.CloudFourTree35403
import Dec03.CloudFourTree14470
import Dec03.CloudFourTree14472
import Dec03.CloudFourTree14574
import Dec03.CloudFourTree14575
import Dec03.CloudFourTree22186
import Dec03.CloudFourTree22193
import Dec03.CloudFourTree22376
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0077
def cuts : List Cut := CloudFourTree21979.cuts ++ CloudFourTree21886.cuts ++ CloudFourTree21887.cuts ++ CloudFourTree14114.cuts ++ CloudFourTree35337.cuts ++ CloudFourTree35394.cuts ++ CloudFourTree35395.cuts ++ CloudFourTree35397.cuts ++ CloudFourTree21889.cuts ++ CloudFourTree35396.cuts ++ CloudFourTree35398.cuts ++ CloudFourTree14116.cuts ++ CloudFourTree35360.cuts ++ CloudFourTree35387.cuts ++ CloudFourTree35351.cuts ++ CloudFourTree21912.cuts ++ CloudFourTree21913.cuts ++ CloudFourTree21914.cuts ++ CloudFourTree35580.cuts ++ CloudFourTree35476.cuts ++ CloudFourTree35477.cuts ++ CloudFourTree35420.cuts ++ CloudFourTree35549.cuts ++ CloudFourTree21897.cuts ++ CloudFourTree14112.cuts ++ CloudFourTree35392.cuts ++ CloudFourTree35393.cuts ++ CloudFourTree35531.cuts ++ CloudFourTree35532.cuts ++ CloudFourTree35533.cuts ++ CloudFourTree35478.cuts ++ CloudFourTree14126.cuts ++ CloudFourTree35480.cuts ++ CloudFourTree35481.cuts ++ CloudFourTree35362.cuts ++ CloudFourTree35363.cuts ++ CloudFourTree35407.cuts ++ CloudFourTree35405.cuts ++ CloudFourTree35406.cuts ++ CloudFourTree21898.cuts ++ CloudFourTree35403.cuts ++ CloudFourTree14470.cuts ++ CloudFourTree14472.cuts ++ CloudFourTree14574.cuts ++ CloudFourTree14575.cuts ++ CloudFourTree22186.cuts ++ CloudFourTree22193.cuts ++ CloudFourTree22376.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree21979.covers (CloudFourRegistrySupport.append CloudFourTree21886.covers (CloudFourRegistrySupport.append CloudFourTree21887.covers (CloudFourRegistrySupport.append CloudFourTree14114.covers (CloudFourRegistrySupport.append CloudFourTree35337.covers (CloudFourRegistrySupport.append CloudFourTree35394.covers (CloudFourRegistrySupport.append CloudFourTree35395.covers (CloudFourRegistrySupport.append CloudFourTree35397.covers (CloudFourRegistrySupport.append CloudFourTree21889.covers (CloudFourRegistrySupport.append CloudFourTree35396.covers (CloudFourRegistrySupport.append CloudFourTree35398.covers (CloudFourRegistrySupport.append CloudFourTree14116.covers (CloudFourRegistrySupport.append CloudFourTree35360.covers (CloudFourRegistrySupport.append CloudFourTree35387.covers (CloudFourRegistrySupport.append CloudFourTree35351.covers (CloudFourRegistrySupport.append CloudFourTree21912.covers (CloudFourRegistrySupport.append CloudFourTree21913.covers (CloudFourRegistrySupport.append CloudFourTree21914.covers (CloudFourRegistrySupport.append CloudFourTree35580.covers (CloudFourRegistrySupport.append CloudFourTree35476.covers (CloudFourRegistrySupport.append CloudFourTree35477.covers (CloudFourRegistrySupport.append CloudFourTree35420.covers (CloudFourRegistrySupport.append CloudFourTree35549.covers (CloudFourRegistrySupport.append CloudFourTree21897.covers (CloudFourRegistrySupport.append CloudFourTree14112.covers (CloudFourRegistrySupport.append CloudFourTree35392.covers (CloudFourRegistrySupport.append CloudFourTree35393.covers (CloudFourRegistrySupport.append CloudFourTree35531.covers (CloudFourRegistrySupport.append CloudFourTree35532.covers (CloudFourRegistrySupport.append CloudFourTree35533.covers (CloudFourRegistrySupport.append CloudFourTree35478.covers (CloudFourRegistrySupport.append CloudFourTree14126.covers (CloudFourRegistrySupport.append CloudFourTree35480.covers (CloudFourRegistrySupport.append CloudFourTree35481.covers (CloudFourRegistrySupport.append CloudFourTree35362.covers (CloudFourRegistrySupport.append CloudFourTree35363.covers (CloudFourRegistrySupport.append CloudFourTree35407.covers (CloudFourRegistrySupport.append CloudFourTree35405.covers (CloudFourRegistrySupport.append CloudFourTree35406.covers (CloudFourRegistrySupport.append CloudFourTree21898.covers (CloudFourRegistrySupport.append CloudFourTree35403.covers (CloudFourRegistrySupport.append CloudFourTree14470.covers (CloudFourRegistrySupport.append CloudFourTree14472.covers (CloudFourRegistrySupport.append CloudFourTree14574.covers (CloudFourRegistrySupport.append CloudFourTree14575.covers (CloudFourRegistrySupport.append CloudFourTree22186.covers (CloudFourRegistrySupport.append CloudFourTree22193.covers (CloudFourTree22376.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0077
