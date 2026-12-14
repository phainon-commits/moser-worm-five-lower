import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourWeightedFloor0747
import Dec03.CloudFourWeightedFloor0748
import Dec03.CloudFourWeightedFloor0749
import Dec03.CloudFourWeightedFloor0750
import Dec03.CloudFourWeightedFloor0751
import Dec03.CloudFourWeightedFloor0752
import Dec03.CloudFourWeightedFloor0753
import Dec03.CloudFourWeightedFloor0754
import Dec03.CloudFourWeightedFloor0755
import Dec03.CloudFourWeightedFloor0756
import Dec03.CloudFourWeightedFloor0757
import Dec03.CloudFourWeightedFloor0758
import Dec03.CloudFourWeightedFloor0759
import Dec03.CloudFourWeightedFloor0760
import Dec03.CloudFourWeightedFloor0761
import Dec03.CloudFourTree28872
import Dec03.CloudFourTree28888
import Dec03.CloudFourTree32094
import Dec03.CloudFourTree08598
import Dec03.CloudFourTree26133
import Dec03.CloudFourTree11083
import Dec03.CloudFourTree26135
import Dec03.CloudFourTree34065
import Dec03.CloudFourTree16976
import Dec03.CloudFourTree30454
import Dec03.CloudFourTree34098
import Dec03.CloudFourTree27498
import Dec03.CloudFourTree16952
import Dec03.CloudFourTree13094
import Dec03.CloudFourTree32086
import Dec03.CloudFourTree32087
import Dec03.CloudFourTree26154
import Dec03.CloudFourTree15498
import Dec03.CloudFourTree17965
import Dec03.CloudFourTree18926
import Dec03.CloudFourTree23266
import Dec03.CloudFourTree26167
import Dec03.CloudFourTree10563
import Dec03.CloudFourTree32146
import Dec03.CloudFourTree35379
import Dec03.CloudFourTree16336
import Dec03.CloudFourTree32141
import Dec03.CloudFourTree20990
import Dec03.CloudFourTree32143
import Dec03.CloudFourTree26171
import Dec03.CloudFourTree26173
import Dec03.CloudFourTree20987
import Dec03.CloudFourTree35445
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0049
def cuts : List Cut := CloudFourWeightedFloor0747.cuts ++ CloudFourWeightedFloor0748.cuts ++ CloudFourWeightedFloor0749.cuts ++ CloudFourWeightedFloor0750.cuts ++ CloudFourWeightedFloor0751.cuts ++ CloudFourWeightedFloor0752.cuts ++ CloudFourWeightedFloor0753.cuts ++ CloudFourWeightedFloor0754.cuts ++ CloudFourWeightedFloor0755.cuts ++ CloudFourWeightedFloor0756.cuts ++ CloudFourWeightedFloor0757.cuts ++ CloudFourWeightedFloor0758.cuts ++ CloudFourWeightedFloor0759.cuts ++ CloudFourWeightedFloor0760.cuts ++ CloudFourWeightedFloor0761.cuts ++ CloudFourTree28872.cuts ++ CloudFourTree28888.cuts ++ CloudFourTree32094.cuts ++ CloudFourTree08598.cuts ++ CloudFourTree26133.cuts ++ CloudFourTree11083.cuts ++ CloudFourTree26135.cuts ++ CloudFourTree34065.cuts ++ CloudFourTree16976.cuts ++ CloudFourTree30454.cuts ++ CloudFourTree34098.cuts ++ CloudFourTree27498.cuts ++ CloudFourTree16952.cuts ++ CloudFourTree13094.cuts ++ CloudFourTree32086.cuts ++ CloudFourTree32087.cuts ++ CloudFourTree26154.cuts ++ CloudFourTree15498.cuts ++ CloudFourTree17965.cuts ++ CloudFourTree18926.cuts ++ CloudFourTree23266.cuts ++ CloudFourTree26167.cuts ++ CloudFourTree10563.cuts ++ CloudFourTree32146.cuts ++ CloudFourTree35379.cuts ++ CloudFourTree16336.cuts ++ CloudFourTree32141.cuts ++ CloudFourTree20990.cuts ++ CloudFourTree32143.cuts ++ CloudFourTree26171.cuts ++ CloudFourTree26173.cuts ++ CloudFourTree20987.cuts ++ CloudFourTree35445.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourWeightedFloor0747.covers) CloudFourWeightedFloor0748.covers) CloudFourWeightedFloor0749.covers) CloudFourWeightedFloor0750.covers) CloudFourWeightedFloor0751.covers) CloudFourWeightedFloor0752.covers) CloudFourWeightedFloor0753.covers) CloudFourWeightedFloor0754.covers) CloudFourWeightedFloor0755.covers) CloudFourWeightedFloor0756.covers) CloudFourWeightedFloor0757.covers) CloudFourWeightedFloor0758.covers) CloudFourWeightedFloor0759.covers) CloudFourWeightedFloor0760.covers) CloudFourWeightedFloor0761.covers) CloudFourTree28872.covers) CloudFourTree28888.covers) CloudFourTree32094.covers) CloudFourTree08598.covers) CloudFourTree26133.covers) CloudFourTree11083.covers) CloudFourTree26135.covers) CloudFourTree34065.covers) CloudFourTree16976.covers) CloudFourTree30454.covers) CloudFourTree34098.covers) CloudFourTree27498.covers) CloudFourTree16952.covers) CloudFourTree13094.covers) CloudFourTree32086.covers) CloudFourTree32087.covers) CloudFourTree26154.covers) CloudFourTree15498.covers) CloudFourTree17965.covers) CloudFourTree18926.covers) CloudFourTree23266.covers) CloudFourTree26167.covers) CloudFourTree10563.covers) CloudFourTree32146.covers) CloudFourTree35379.covers) CloudFourTree16336.covers) CloudFourTree32141.covers) CloudFourTree20990.covers) CloudFourTree32143.covers) CloudFourTree26171.covers) CloudFourTree26173.covers) CloudFourTree20987.covers) CloudFourTree35445.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0049
