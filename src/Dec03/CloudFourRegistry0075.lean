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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree35443.covers) CloudFourTree35444.covers) CloudFourTree35567.covers) CloudFourTree35546.covers) CloudFourTree35687.covers) CloudFourTree36534.covers) CloudFourTree21939.covers) CloudFourTree21940.covers) CloudFourTree21963.covers) CloudFourTree21964.covers) CloudFourTree21966.covers) CloudFourTree21942.covers) CloudFourTree21943.covers) CloudFourTree21944.covers) CloudFourTree21945.covers) CloudFourTree21946.covers) CloudFourTree35472.covers) CloudFourTree35464.covers) CloudFourTree35465.covers) CloudFourTree35466.covers) CloudFourTree35467.covers) CloudFourTree35502.covers) CloudFourTree21909.covers) CloudFourTree21910.covers) CloudFourTree21911.covers) CloudFourTree21941.covers) CloudFourTree35504.covers) CloudFourTree35512.covers) CloudFourTree35505.covers) CloudFourTree35508.covers) CloudFourTree35513.covers) CloudFourTree35517.covers) CloudFourTree35463.covers) CloudFourTree35507.covers) CloudFourTree35516.covers) CloudFourTree35519.covers) CloudFourTree35498.covers) CloudFourTree21967.covers) CloudFourTree21968.covers) CloudFourTree21969.covers) CloudFourTree21970.covers) CloudFourTree14155.covers) CloudFourTree14156.covers) CloudFourTree14158.covers) CloudFourTree14160.covers) CloudFourTree35506.covers) CloudFourTree35515.covers) CloudFourTree35518.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0075
