import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree14608
import Dec03.CloudFourTree14609
import Dec03.CloudFourTree14610
import Dec03.CloudFourTree14611
import Dec03.CloudFourTree14612
import Dec03.CloudFourTree14613
import Dec03.CloudFourTree14614
import Dec03.CloudFourTree14615
import Dec03.CloudFourTree14616
import Dec03.CloudFourTree14803
import Dec03.CloudFourTree22394
import Dec03.CloudFourTree22395
import Dec03.CloudFourTree22399
import Dec03.CloudFourTree22400
import Dec03.CloudFourTree22401
import Dec03.CloudFourTree22402
import Dec03.CloudFourTree22405
import Dec03.CloudFourTree22406
import Dec03.CloudFourTree22407
import Dec03.CloudFourTree22408
import Dec03.CloudFourTree22415
import Dec03.CloudFourTree22416
import Dec03.CloudFourTree22421
import Dec03.CloudFourTree22422
import Dec03.CloudFourTree22423
import Dec03.CloudFourTree22427
import Dec03.CloudFourTree22428
import Dec03.CloudFourTree22429
import Dec03.CloudFourTree22433
import Dec03.CloudFourTree22436
import Dec03.CloudFourTree22438
import Dec03.CloudFourTree22448
import Dec03.CloudFourTree22453
import Dec03.CloudFourTree22454
import Dec03.CloudFourTree22455
import Dec03.CloudFourTree22459
import Dec03.CloudFourTree22460
import Dec03.CloudFourTree22461
import Dec03.CloudFourTree22466
import Dec03.CloudFourTree22467
import Dec03.CloudFourTree22468
import Dec03.CloudFourTree23521
import Dec03.CloudFourTree23522
import Dec03.CloudFourTree23539
import Dec03.CloudFourTree07351
import Dec03.CloudFourTree14602
import Dec03.CloudFourTree14604
import Dec03.CloudFourTree14630
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0062
def cuts : List Cut := CloudFourTree14608.cuts ++ CloudFourTree14609.cuts ++ CloudFourTree14610.cuts ++ CloudFourTree14611.cuts ++ CloudFourTree14612.cuts ++ CloudFourTree14613.cuts ++ CloudFourTree14614.cuts ++ CloudFourTree14615.cuts ++ CloudFourTree14616.cuts ++ CloudFourTree14803.cuts ++ CloudFourTree22394.cuts ++ CloudFourTree22395.cuts ++ CloudFourTree22399.cuts ++ CloudFourTree22400.cuts ++ CloudFourTree22401.cuts ++ CloudFourTree22402.cuts ++ CloudFourTree22405.cuts ++ CloudFourTree22406.cuts ++ CloudFourTree22407.cuts ++ CloudFourTree22408.cuts ++ CloudFourTree22415.cuts ++ CloudFourTree22416.cuts ++ CloudFourTree22421.cuts ++ CloudFourTree22422.cuts ++ CloudFourTree22423.cuts ++ CloudFourTree22427.cuts ++ CloudFourTree22428.cuts ++ CloudFourTree22429.cuts ++ CloudFourTree22433.cuts ++ CloudFourTree22436.cuts ++ CloudFourTree22438.cuts ++ CloudFourTree22448.cuts ++ CloudFourTree22453.cuts ++ CloudFourTree22454.cuts ++ CloudFourTree22455.cuts ++ CloudFourTree22459.cuts ++ CloudFourTree22460.cuts ++ CloudFourTree22461.cuts ++ CloudFourTree22466.cuts ++ CloudFourTree22467.cuts ++ CloudFourTree22468.cuts ++ CloudFourTree23521.cuts ++ CloudFourTree23522.cuts ++ CloudFourTree23539.cuts ++ CloudFourTree07351.cuts ++ CloudFourTree14602.cuts ++ CloudFourTree14604.cuts ++ CloudFourTree14630.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree14608.covers (CloudFourRegistrySupport.append CloudFourTree14609.covers (CloudFourRegistrySupport.append CloudFourTree14610.covers (CloudFourRegistrySupport.append CloudFourTree14611.covers (CloudFourRegistrySupport.append CloudFourTree14612.covers (CloudFourRegistrySupport.append CloudFourTree14613.covers (CloudFourRegistrySupport.append CloudFourTree14614.covers (CloudFourRegistrySupport.append CloudFourTree14615.covers (CloudFourRegistrySupport.append CloudFourTree14616.covers (CloudFourRegistrySupport.append CloudFourTree14803.covers (CloudFourRegistrySupport.append CloudFourTree22394.covers (CloudFourRegistrySupport.append CloudFourTree22395.covers (CloudFourRegistrySupport.append CloudFourTree22399.covers (CloudFourRegistrySupport.append CloudFourTree22400.covers (CloudFourRegistrySupport.append CloudFourTree22401.covers (CloudFourRegistrySupport.append CloudFourTree22402.covers (CloudFourRegistrySupport.append CloudFourTree22405.covers (CloudFourRegistrySupport.append CloudFourTree22406.covers (CloudFourRegistrySupport.append CloudFourTree22407.covers (CloudFourRegistrySupport.append CloudFourTree22408.covers (CloudFourRegistrySupport.append CloudFourTree22415.covers (CloudFourRegistrySupport.append CloudFourTree22416.covers (CloudFourRegistrySupport.append CloudFourTree22421.covers (CloudFourRegistrySupport.append CloudFourTree22422.covers (CloudFourRegistrySupport.append CloudFourTree22423.covers (CloudFourRegistrySupport.append CloudFourTree22427.covers (CloudFourRegistrySupport.append CloudFourTree22428.covers (CloudFourRegistrySupport.append CloudFourTree22429.covers (CloudFourRegistrySupport.append CloudFourTree22433.covers (CloudFourRegistrySupport.append CloudFourTree22436.covers (CloudFourRegistrySupport.append CloudFourTree22438.covers (CloudFourRegistrySupport.append CloudFourTree22448.covers (CloudFourRegistrySupport.append CloudFourTree22453.covers (CloudFourRegistrySupport.append CloudFourTree22454.covers (CloudFourRegistrySupport.append CloudFourTree22455.covers (CloudFourRegistrySupport.append CloudFourTree22459.covers (CloudFourRegistrySupport.append CloudFourTree22460.covers (CloudFourRegistrySupport.append CloudFourTree22461.covers (CloudFourRegistrySupport.append CloudFourTree22466.covers (CloudFourRegistrySupport.append CloudFourTree22467.covers (CloudFourRegistrySupport.append CloudFourTree22468.covers (CloudFourRegistrySupport.append CloudFourTree23521.covers (CloudFourRegistrySupport.append CloudFourTree23522.covers (CloudFourRegistrySupport.append CloudFourTree23539.covers (CloudFourRegistrySupport.append CloudFourTree07351.covers (CloudFourRegistrySupport.append CloudFourTree14602.covers (CloudFourRegistrySupport.append CloudFourTree14604.covers (CloudFourTree14630.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0062
