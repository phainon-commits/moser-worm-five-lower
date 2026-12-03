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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree14307.covers (CloudFourRegistrySupport.append CloudFourTree14312.covers (CloudFourRegistrySupport.append CloudFourTree14412.covers (CloudFourRegistrySupport.append CloudFourTree14414.covers (CloudFourRegistrySupport.append CloudFourTree14415.covers (CloudFourRegistrySupport.append CloudFourTree14416.covers (CloudFourRegistrySupport.append CloudFourTree14417.covers (CloudFourRegistrySupport.append CloudFourTree14419.covers (CloudFourRegistrySupport.append CloudFourTree14421.covers (CloudFourRegistrySupport.append CloudFourTree14422.covers (CloudFourRegistrySupport.append CloudFourTree14424.covers (CloudFourRegistrySupport.append CloudFourTree14425.covers (CloudFourRegistrySupport.append CloudFourTree14427.covers (CloudFourRegistrySupport.append CloudFourTree14428.covers (CloudFourRegistrySupport.append CloudFourTree14432.covers (CloudFourRegistrySupport.append CloudFourTree14433.covers (CloudFourRegistrySupport.append CloudFourTree14434.covers (CloudFourRegistrySupport.append CloudFourTree14436.covers (CloudFourRegistrySupport.append CloudFourTree14438.covers (CloudFourRegistrySupport.append CloudFourTree14446.covers (CloudFourRegistrySupport.append CloudFourTree14448.covers (CloudFourRegistrySupport.append CloudFourTree14452.covers (CloudFourRegistrySupport.append CloudFourTree14454.covers (CloudFourRegistrySupport.append CloudFourTree14456.covers (CloudFourRegistrySupport.append CloudFourTree14457.covers (CloudFourRegistrySupport.append CloudFourTree14458.covers (CloudFourRegistrySupport.append CloudFourTree14460.covers (CloudFourRegistrySupport.append CloudFourTree14462.covers (CloudFourRegistrySupport.append CloudFourTree14464.covers (CloudFourRegistrySupport.append CloudFourTree14465.covers (CloudFourRegistrySupport.append CloudFourTree14467.covers (CloudFourRegistrySupport.append CloudFourTree09619.covers (CloudFourRegistrySupport.append CloudFourTree11957.covers (CloudFourRegistrySupport.append CloudFourTree11958.covers (CloudFourRegistrySupport.append CloudFourTree15100.covers (CloudFourRegistrySupport.append CloudFourTree21387.covers (CloudFourRegistrySupport.append CloudFourTree32717.covers (CloudFourRegistrySupport.append CloudFourTree32710.covers (CloudFourRegistrySupport.append CloudFourTree26504.covers (CloudFourRegistrySupport.append CloudFourTree32700.covers (CloudFourRegistrySupport.append CloudFourTree35571.covers (CloudFourRegistrySupport.append CloudFourTree15748.covers (CloudFourRegistrySupport.append CloudFourTree32704.covers (CloudFourRegistrySupport.append CloudFourTree30903.covers (CloudFourRegistrySupport.append CloudFourTree30921.covers (CloudFourRegistrySupport.append CloudFourTree22895.covers (CloudFourRegistrySupport.append CloudFourTree00139.covers (CloudFourTree03241.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0058
