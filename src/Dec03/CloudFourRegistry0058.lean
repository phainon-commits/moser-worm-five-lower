import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree14307
import Dec03.CloudFourTree14312
import Dec03.CloudFourTree14412
import Dec03.CloudFourTree14414
import Dec03.CloudFourTree14415
import Dec03.CloudFourTree14416
import Dec03.CloudFourTree14417
import Dec03.CloudFourTree14419
import Dec03.CloudFourTree14421
import Dec03.CloudFourTree14422
import Dec03.CloudFourTree14424
import Dec03.CloudFourTree14425
import Dec03.CloudFourTree14427
import Dec03.CloudFourTree14428
import Dec03.CloudFourTree14432
import Dec03.CloudFourTree14433
import Dec03.CloudFourTree14434
import Dec03.CloudFourTree14436
import Dec03.CloudFourTree14438
import Dec03.CloudFourTree14446
import Dec03.CloudFourTree14448
import Dec03.CloudFourTree14452
import Dec03.CloudFourTree14454
import Dec03.CloudFourTree14456
import Dec03.CloudFourTree14457
import Dec03.CloudFourTree14458
import Dec03.CloudFourTree14460
import Dec03.CloudFourTree14462
import Dec03.CloudFourTree14464
import Dec03.CloudFourTree14465
import Dec03.CloudFourTree14467
import Dec03.CloudFourTree09619
import Dec03.CloudFourTree11957
import Dec03.CloudFourTree11958
import Dec03.CloudFourTree15100
import Dec03.CloudFourTree21387
import Dec03.CloudFourTree32717
import Dec03.CloudFourTree32710
import Dec03.CloudFourTree26504
import Dec03.CloudFourTree32700
import Dec03.CloudFourTree35571
import Dec03.CloudFourTree15748
import Dec03.CloudFourTree32704
import Dec03.CloudFourTree30903
import Dec03.CloudFourTree30921
import Dec03.CloudFourTree22895
import Dec03.CloudFourTree00139
import Dec03.CloudFourTree03241
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0058
def cuts : List Cut := CloudFourTree14307.cuts ++ CloudFourTree14312.cuts ++ CloudFourTree14412.cuts ++ CloudFourTree14414.cuts ++ CloudFourTree14415.cuts ++ CloudFourTree14416.cuts ++ CloudFourTree14417.cuts ++ CloudFourTree14419.cuts ++ CloudFourTree14421.cuts ++ CloudFourTree14422.cuts ++ CloudFourTree14424.cuts ++ CloudFourTree14425.cuts ++ CloudFourTree14427.cuts ++ CloudFourTree14428.cuts ++ CloudFourTree14432.cuts ++ CloudFourTree14433.cuts ++ CloudFourTree14434.cuts ++ CloudFourTree14436.cuts ++ CloudFourTree14438.cuts ++ CloudFourTree14446.cuts ++ CloudFourTree14448.cuts ++ CloudFourTree14452.cuts ++ CloudFourTree14454.cuts ++ CloudFourTree14456.cuts ++ CloudFourTree14457.cuts ++ CloudFourTree14458.cuts ++ CloudFourTree14460.cuts ++ CloudFourTree14462.cuts ++ CloudFourTree14464.cuts ++ CloudFourTree14465.cuts ++ CloudFourTree14467.cuts ++ CloudFourTree09619.cuts ++ CloudFourTree11957.cuts ++ CloudFourTree11958.cuts ++ CloudFourTree15100.cuts ++ CloudFourTree21387.cuts ++ CloudFourTree32717.cuts ++ CloudFourTree32710.cuts ++ CloudFourTree26504.cuts ++ CloudFourTree32700.cuts ++ CloudFourTree35571.cuts ++ CloudFourTree15748.cuts ++ CloudFourTree32704.cuts ++ CloudFourTree30903.cuts ++ CloudFourTree30921.cuts ++ CloudFourTree22895.cuts ++ CloudFourTree00139.cuts ++ CloudFourTree03241.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree14307.covers) CloudFourTree14312.covers) CloudFourTree14412.covers) CloudFourTree14414.covers) CloudFourTree14415.covers) CloudFourTree14416.covers) CloudFourTree14417.covers) CloudFourTree14419.covers) CloudFourTree14421.covers) CloudFourTree14422.covers) CloudFourTree14424.covers) CloudFourTree14425.covers) CloudFourTree14427.covers) CloudFourTree14428.covers) CloudFourTree14432.covers) CloudFourTree14433.covers) CloudFourTree14434.covers) CloudFourTree14436.covers) CloudFourTree14438.covers) CloudFourTree14446.covers) CloudFourTree14448.covers) CloudFourTree14452.covers) CloudFourTree14454.covers) CloudFourTree14456.covers) CloudFourTree14457.covers) CloudFourTree14458.covers) CloudFourTree14460.covers) CloudFourTree14462.covers) CloudFourTree14464.covers) CloudFourTree14465.covers) CloudFourTree14467.covers) CloudFourTree09619.covers) CloudFourTree11957.covers) CloudFourTree11958.covers) CloudFourTree15100.covers) CloudFourTree21387.covers) CloudFourTree32717.covers) CloudFourTree32710.covers) CloudFourTree26504.covers) CloudFourTree32700.covers) CloudFourTree35571.covers) CloudFourTree15748.covers) CloudFourTree32704.covers) CloudFourTree30903.covers) CloudFourTree30921.covers) CloudFourTree22895.covers) CloudFourTree00139.covers) CloudFourTree03241.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0058
