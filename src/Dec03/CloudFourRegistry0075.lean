import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree35443
import Dec03.CloudFourTree35444
import Dec03.CloudFourTree35567
import Dec03.CloudFourTree35546
import Dec03.CloudFourTree35687
import Dec03.CloudFourTree36534
import Dec03.CloudFourTree21939
import Dec03.CloudFourTree21940
import Dec03.CloudFourTree21963
import Dec03.CloudFourTree21964
import Dec03.CloudFourTree21966
import Dec03.CloudFourTree21942
import Dec03.CloudFourTree21943
import Dec03.CloudFourTree21944
import Dec03.CloudFourTree21945
import Dec03.CloudFourTree21946
import Dec03.CloudFourTree35472
import Dec03.CloudFourTree35464
import Dec03.CloudFourTree35465
import Dec03.CloudFourTree35466
import Dec03.CloudFourTree35467
import Dec03.CloudFourTree35502
import Dec03.CloudFourTree21909
import Dec03.CloudFourTree21910
import Dec03.CloudFourTree21911
import Dec03.CloudFourTree21941
import Dec03.CloudFourTree35504
import Dec03.CloudFourTree35512
import Dec03.CloudFourTree35505
import Dec03.CloudFourTree35508
import Dec03.CloudFourTree35513
import Dec03.CloudFourTree35517
import Dec03.CloudFourTree35463
import Dec03.CloudFourTree35507
import Dec03.CloudFourTree35516
import Dec03.CloudFourTree35519
import Dec03.CloudFourTree35498
import Dec03.CloudFourTree21967
import Dec03.CloudFourTree21968
import Dec03.CloudFourTree21969
import Dec03.CloudFourTree21970
import Dec03.CloudFourTree14155
import Dec03.CloudFourTree14156
import Dec03.CloudFourTree14158
import Dec03.CloudFourTree14160
import Dec03.CloudFourTree35506
import Dec03.CloudFourTree35515
import Dec03.CloudFourTree35518
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0075
def cuts : List Cut := CloudFourTree35443.cuts ++ CloudFourTree35444.cuts ++ CloudFourTree35567.cuts ++ CloudFourTree35546.cuts ++ CloudFourTree35687.cuts ++ CloudFourTree36534.cuts ++ CloudFourTree21939.cuts ++ CloudFourTree21940.cuts ++ CloudFourTree21963.cuts ++ CloudFourTree21964.cuts ++ CloudFourTree21966.cuts ++ CloudFourTree21942.cuts ++ CloudFourTree21943.cuts ++ CloudFourTree21944.cuts ++ CloudFourTree21945.cuts ++ CloudFourTree21946.cuts ++ CloudFourTree35472.cuts ++ CloudFourTree35464.cuts ++ CloudFourTree35465.cuts ++ CloudFourTree35466.cuts ++ CloudFourTree35467.cuts ++ CloudFourTree35502.cuts ++ CloudFourTree21909.cuts ++ CloudFourTree21910.cuts ++ CloudFourTree21911.cuts ++ CloudFourTree21941.cuts ++ CloudFourTree35504.cuts ++ CloudFourTree35512.cuts ++ CloudFourTree35505.cuts ++ CloudFourTree35508.cuts ++ CloudFourTree35513.cuts ++ CloudFourTree35517.cuts ++ CloudFourTree35463.cuts ++ CloudFourTree35507.cuts ++ CloudFourTree35516.cuts ++ CloudFourTree35519.cuts ++ CloudFourTree35498.cuts ++ CloudFourTree21967.cuts ++ CloudFourTree21968.cuts ++ CloudFourTree21969.cuts ++ CloudFourTree21970.cuts ++ CloudFourTree14155.cuts ++ CloudFourTree14156.cuts ++ CloudFourTree14158.cuts ++ CloudFourTree14160.cuts ++ CloudFourTree35506.cuts ++ CloudFourTree35515.cuts ++ CloudFourTree35518.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree35443.covers (CloudFourRegistrySupport.append CloudFourTree35444.covers (CloudFourRegistrySupport.append CloudFourTree35567.covers (CloudFourRegistrySupport.append CloudFourTree35546.covers (CloudFourRegistrySupport.append CloudFourTree35687.covers (CloudFourRegistrySupport.append CloudFourTree36534.covers (CloudFourRegistrySupport.append CloudFourTree21939.covers (CloudFourRegistrySupport.append CloudFourTree21940.covers (CloudFourRegistrySupport.append CloudFourTree21963.covers (CloudFourRegistrySupport.append CloudFourTree21964.covers (CloudFourRegistrySupport.append CloudFourTree21966.covers (CloudFourRegistrySupport.append CloudFourTree21942.covers (CloudFourRegistrySupport.append CloudFourTree21943.covers (CloudFourRegistrySupport.append CloudFourTree21944.covers (CloudFourRegistrySupport.append CloudFourTree21945.covers (CloudFourRegistrySupport.append CloudFourTree21946.covers (CloudFourRegistrySupport.append CloudFourTree35472.covers (CloudFourRegistrySupport.append CloudFourTree35464.covers (CloudFourRegistrySupport.append CloudFourTree35465.covers (CloudFourRegistrySupport.append CloudFourTree35466.covers (CloudFourRegistrySupport.append CloudFourTree35467.covers (CloudFourRegistrySupport.append CloudFourTree35502.covers (CloudFourRegistrySupport.append CloudFourTree21909.covers (CloudFourRegistrySupport.append CloudFourTree21910.covers (CloudFourRegistrySupport.append CloudFourTree21911.covers (CloudFourRegistrySupport.append CloudFourTree21941.covers (CloudFourRegistrySupport.append CloudFourTree35504.covers (CloudFourRegistrySupport.append CloudFourTree35512.covers (CloudFourRegistrySupport.append CloudFourTree35505.covers (CloudFourRegistrySupport.append CloudFourTree35508.covers (CloudFourRegistrySupport.append CloudFourTree35513.covers (CloudFourRegistrySupport.append CloudFourTree35517.covers (CloudFourRegistrySupport.append CloudFourTree35463.covers (CloudFourRegistrySupport.append CloudFourTree35507.covers (CloudFourRegistrySupport.append CloudFourTree35516.covers (CloudFourRegistrySupport.append CloudFourTree35519.covers (CloudFourRegistrySupport.append CloudFourTree35498.covers (CloudFourRegistrySupport.append CloudFourTree21967.covers (CloudFourRegistrySupport.append CloudFourTree21968.covers (CloudFourRegistrySupport.append CloudFourTree21969.covers (CloudFourRegistrySupport.append CloudFourTree21970.covers (CloudFourRegistrySupport.append CloudFourTree14155.covers (CloudFourRegistrySupport.append CloudFourTree14156.covers (CloudFourRegistrySupport.append CloudFourTree14158.covers (CloudFourRegistrySupport.append CloudFourTree14160.covers (CloudFourRegistrySupport.append CloudFourTree35506.covers (CloudFourRegistrySupport.append CloudFourTree35515.covers (CloudFourTree35518.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0075
