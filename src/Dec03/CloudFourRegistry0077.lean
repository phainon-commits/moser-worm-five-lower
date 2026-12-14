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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree21979.covers) CloudFourTree21886.covers) CloudFourTree21887.covers) CloudFourTree14114.covers) CloudFourTree35337.covers) CloudFourTree35394.covers) CloudFourTree35395.covers) CloudFourTree35397.covers) CloudFourTree21889.covers) CloudFourTree35396.covers) CloudFourTree35398.covers) CloudFourTree14116.covers) CloudFourTree35360.covers) CloudFourTree35387.covers) CloudFourTree35351.covers) CloudFourTree21912.covers) CloudFourTree21913.covers) CloudFourTree21914.covers) CloudFourTree35580.covers) CloudFourTree35476.covers) CloudFourTree35477.covers) CloudFourTree35420.covers) CloudFourTree35549.covers) CloudFourTree21897.covers) CloudFourTree14112.covers) CloudFourTree35392.covers) CloudFourTree35393.covers) CloudFourTree35531.covers) CloudFourTree35532.covers) CloudFourTree35533.covers) CloudFourTree35478.covers) CloudFourTree14126.covers) CloudFourTree35480.covers) CloudFourTree35481.covers) CloudFourTree35362.covers) CloudFourTree35363.covers) CloudFourTree35407.covers) CloudFourTree35405.covers) CloudFourTree35406.covers) CloudFourTree21898.covers) CloudFourTree35403.covers) CloudFourTree14470.covers) CloudFourTree14472.covers) CloudFourTree14574.covers) CloudFourTree14575.covers) CloudFourTree22186.covers) CloudFourTree22193.covers) CloudFourTree22376.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0077
