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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree14149.covers) CloudFourTree14150.covers) CloudFourTree14151.covers) CloudFourTree14152.covers) CloudFourTree14153.covers) CloudFourTree14154.covers) CloudFourTree21948.covers) CloudFourTree21949.covers) CloudFourTree21950.covers) CloudFourTree21955.covers) CloudFourTree21956.covers) CloudFourTree21957.covers) CloudFourTree21951.covers) CloudFourTree21953.covers) CloudFourTree21958.covers) CloudFourTree21959.covers) CloudFourTree21960.covers) CloudFourTree21961.covers) CloudFourTree21962.covers) CloudFourTree15166.covers) CloudFourTree22848.covers) CloudFourTree22849.covers) CloudFourTree36170.covers) CloudFourTree22614.covers) CloudFourTree22615.covers) CloudFourTree14759.covers) CloudFourTree14863.covers) CloudFourTree14891.covers) CloudFourTree14893.covers) CloudFourTree14906.covers) CloudFourTree36401.covers) CloudFourTree15150.covers) CloudFourTree14656.covers) CloudFourTree14674.covers) CloudFourTree14675.covers) CloudFourTree36158.covers) CloudFourTree36475.covers) CloudFourTree36476.covers) CloudFourTree14760.covers) CloudFourTree36214.covers) CloudFourTree14757.covers) CloudFourTree14916.covers) CloudFourTree36498.covers) CloudFourTree14166.covers) CloudFourTree14167.covers) CloudFourTree14585.covers) CloudFourTree22437.covers) CloudFourTree22472.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0081
