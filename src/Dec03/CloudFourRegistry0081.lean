import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree14149
import Dec03.CloudFourTree14150
import Dec03.CloudFourTree14151
import Dec03.CloudFourTree14152
import Dec03.CloudFourTree14153
import Dec03.CloudFourTree14154
import Dec03.CloudFourTree21948
import Dec03.CloudFourTree21949
import Dec03.CloudFourTree21950
import Dec03.CloudFourTree21955
import Dec03.CloudFourTree21956
import Dec03.CloudFourTree21957
import Dec03.CloudFourTree21951
import Dec03.CloudFourTree21953
import Dec03.CloudFourTree21958
import Dec03.CloudFourTree21959
import Dec03.CloudFourTree21960
import Dec03.CloudFourTree21961
import Dec03.CloudFourTree21962
import Dec03.CloudFourTree15166
import Dec03.CloudFourTree22848
import Dec03.CloudFourTree22849
import Dec03.CloudFourTree36170
import Dec03.CloudFourTree22614
import Dec03.CloudFourTree22615
import Dec03.CloudFourTree14759
import Dec03.CloudFourTree14863
import Dec03.CloudFourTree14891
import Dec03.CloudFourTree14893
import Dec03.CloudFourTree14906
import Dec03.CloudFourTree36401
import Dec03.CloudFourTree15150
import Dec03.CloudFourTree14656
import Dec03.CloudFourTree14674
import Dec03.CloudFourTree14675
import Dec03.CloudFourTree36158
import Dec03.CloudFourTree36475
import Dec03.CloudFourTree36476
import Dec03.CloudFourTree14760
import Dec03.CloudFourTree36214
import Dec03.CloudFourTree14757
import Dec03.CloudFourTree14916
import Dec03.CloudFourTree36498
import Dec03.CloudFourTree14166
import Dec03.CloudFourTree14167
import Dec03.CloudFourTree14585
import Dec03.CloudFourTree22437
import Dec03.CloudFourTree22472
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0081
def cuts : List Cut := CloudFourTree14149.cuts ++ CloudFourTree14150.cuts ++ CloudFourTree14151.cuts ++ CloudFourTree14152.cuts ++ CloudFourTree14153.cuts ++ CloudFourTree14154.cuts ++ CloudFourTree21948.cuts ++ CloudFourTree21949.cuts ++ CloudFourTree21950.cuts ++ CloudFourTree21955.cuts ++ CloudFourTree21956.cuts ++ CloudFourTree21957.cuts ++ CloudFourTree21951.cuts ++ CloudFourTree21953.cuts ++ CloudFourTree21958.cuts ++ CloudFourTree21959.cuts ++ CloudFourTree21960.cuts ++ CloudFourTree21961.cuts ++ CloudFourTree21962.cuts ++ CloudFourTree15166.cuts ++ CloudFourTree22848.cuts ++ CloudFourTree22849.cuts ++ CloudFourTree36170.cuts ++ CloudFourTree22614.cuts ++ CloudFourTree22615.cuts ++ CloudFourTree14759.cuts ++ CloudFourTree14863.cuts ++ CloudFourTree14891.cuts ++ CloudFourTree14893.cuts ++ CloudFourTree14906.cuts ++ CloudFourTree36401.cuts ++ CloudFourTree15150.cuts ++ CloudFourTree14656.cuts ++ CloudFourTree14674.cuts ++ CloudFourTree14675.cuts ++ CloudFourTree36158.cuts ++ CloudFourTree36475.cuts ++ CloudFourTree36476.cuts ++ CloudFourTree14760.cuts ++ CloudFourTree36214.cuts ++ CloudFourTree14757.cuts ++ CloudFourTree14916.cuts ++ CloudFourTree36498.cuts ++ CloudFourTree14166.cuts ++ CloudFourTree14167.cuts ++ CloudFourTree14585.cuts ++ CloudFourTree22437.cuts ++ CloudFourTree22472.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree14149.covers (CloudFourRegistrySupport.append CloudFourTree14150.covers (CloudFourRegistrySupport.append CloudFourTree14151.covers (CloudFourRegistrySupport.append CloudFourTree14152.covers (CloudFourRegistrySupport.append CloudFourTree14153.covers (CloudFourRegistrySupport.append CloudFourTree14154.covers (CloudFourRegistrySupport.append CloudFourTree21948.covers (CloudFourRegistrySupport.append CloudFourTree21949.covers (CloudFourRegistrySupport.append CloudFourTree21950.covers (CloudFourRegistrySupport.append CloudFourTree21955.covers (CloudFourRegistrySupport.append CloudFourTree21956.covers (CloudFourRegistrySupport.append CloudFourTree21957.covers (CloudFourRegistrySupport.append CloudFourTree21951.covers (CloudFourRegistrySupport.append CloudFourTree21953.covers (CloudFourRegistrySupport.append CloudFourTree21958.covers (CloudFourRegistrySupport.append CloudFourTree21959.covers (CloudFourRegistrySupport.append CloudFourTree21960.covers (CloudFourRegistrySupport.append CloudFourTree21961.covers (CloudFourRegistrySupport.append CloudFourTree21962.covers (CloudFourRegistrySupport.append CloudFourTree15166.covers (CloudFourRegistrySupport.append CloudFourTree22848.covers (CloudFourRegistrySupport.append CloudFourTree22849.covers (CloudFourRegistrySupport.append CloudFourTree36170.covers (CloudFourRegistrySupport.append CloudFourTree22614.covers (CloudFourRegistrySupport.append CloudFourTree22615.covers (CloudFourRegistrySupport.append CloudFourTree14759.covers (CloudFourRegistrySupport.append CloudFourTree14863.covers (CloudFourRegistrySupport.append CloudFourTree14891.covers (CloudFourRegistrySupport.append CloudFourTree14893.covers (CloudFourRegistrySupport.append CloudFourTree14906.covers (CloudFourRegistrySupport.append CloudFourTree36401.covers (CloudFourRegistrySupport.append CloudFourTree15150.covers (CloudFourRegistrySupport.append CloudFourTree14656.covers (CloudFourRegistrySupport.append CloudFourTree14674.covers (CloudFourRegistrySupport.append CloudFourTree14675.covers (CloudFourRegistrySupport.append CloudFourTree36158.covers (CloudFourRegistrySupport.append CloudFourTree36475.covers (CloudFourRegistrySupport.append CloudFourTree36476.covers (CloudFourRegistrySupport.append CloudFourTree14760.covers (CloudFourRegistrySupport.append CloudFourTree36214.covers (CloudFourRegistrySupport.append CloudFourTree14757.covers (CloudFourRegistrySupport.append CloudFourTree14916.covers (CloudFourRegistrySupport.append CloudFourTree36498.covers (CloudFourRegistrySupport.append CloudFourTree14166.covers (CloudFourRegistrySupport.append CloudFourTree14167.covers (CloudFourRegistrySupport.append CloudFourTree14585.covers (CloudFourRegistrySupport.append CloudFourTree22437.covers (CloudFourTree22472.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0081
