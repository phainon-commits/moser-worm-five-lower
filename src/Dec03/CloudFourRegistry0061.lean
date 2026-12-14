import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree05172
import Dec03.CloudFourTree14143
import Dec03.CloudFourTree14145
import Dec03.CloudFourTree15855
import Dec03.CloudFourTree21954
import Dec03.CloudFourTree21952
import Dec03.CloudFourTree21705
import Dec03.CloudFourTree22611
import Dec03.CloudFourTree22613
import Dec03.CloudFourTree22627
import Dec03.CloudFourTree14877
import Dec03.CloudFourTree14878
import Dec03.CloudFourTree14894
import Dec03.CloudFourTree36257
import Dec03.CloudFourTree17508
import Dec03.CloudFourTree23252
import Dec03.CloudFourTree36565
import Dec03.CloudFourTree07546
import Dec03.CloudFourTree14669
import Dec03.CloudFourTree14670
import Dec03.CloudFourTree14671
import Dec03.CloudFourTree14672
import Dec03.CloudFourTree14673
import Dec03.CloudFourTree14857
import Dec03.CloudFourTree14858
import Dec03.CloudFourTree14859
import Dec03.CloudFourTree14860
import Dec03.CloudFourTree21696
import Dec03.CloudFourTree36432
import Dec03.CloudFourTree36433
import Dec03.CloudFourTree14905
import Dec03.CloudFourTree26868
import Dec03.CloudFourTree36946
import Dec03.CloudFourTree21936
import Dec03.CloudFourTree14758
import Dec03.CloudFourTree07938
import Dec03.CloudFourTree14168
import Dec03.CloudFourTree07366
import Dec03.CloudFourTree14582
import Dec03.CloudFourTree14584
import Dec03.CloudFourTree14586
import Dec03.CloudFourTree14587
import Dec03.CloudFourTree14588
import Dec03.CloudFourTree14589
import Dec03.CloudFourTree14590
import Dec03.CloudFourTree14591
import Dec03.CloudFourTree14605
import Dec03.CloudFourTree14607
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0061
def cuts : List Cut := CloudFourTree05172.cuts ++ CloudFourTree14143.cuts ++ CloudFourTree14145.cuts ++ CloudFourTree15855.cuts ++ CloudFourTree21954.cuts ++ CloudFourTree21952.cuts ++ CloudFourTree21705.cuts ++ CloudFourTree22611.cuts ++ CloudFourTree22613.cuts ++ CloudFourTree22627.cuts ++ CloudFourTree14877.cuts ++ CloudFourTree14878.cuts ++ CloudFourTree14894.cuts ++ CloudFourTree36257.cuts ++ CloudFourTree17508.cuts ++ CloudFourTree23252.cuts ++ CloudFourTree36565.cuts ++ CloudFourTree07546.cuts ++ CloudFourTree14669.cuts ++ CloudFourTree14670.cuts ++ CloudFourTree14671.cuts ++ CloudFourTree14672.cuts ++ CloudFourTree14673.cuts ++ CloudFourTree14857.cuts ++ CloudFourTree14858.cuts ++ CloudFourTree14859.cuts ++ CloudFourTree14860.cuts ++ CloudFourTree21696.cuts ++ CloudFourTree36432.cuts ++ CloudFourTree36433.cuts ++ CloudFourTree14905.cuts ++ CloudFourTree26868.cuts ++ CloudFourTree36946.cuts ++ CloudFourTree21936.cuts ++ CloudFourTree14758.cuts ++ CloudFourTree07938.cuts ++ CloudFourTree14168.cuts ++ CloudFourTree07366.cuts ++ CloudFourTree14582.cuts ++ CloudFourTree14584.cuts ++ CloudFourTree14586.cuts ++ CloudFourTree14587.cuts ++ CloudFourTree14588.cuts ++ CloudFourTree14589.cuts ++ CloudFourTree14590.cuts ++ CloudFourTree14591.cuts ++ CloudFourTree14605.cuts ++ CloudFourTree14607.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree05172.covers) CloudFourTree14143.covers) CloudFourTree14145.covers) CloudFourTree15855.covers) CloudFourTree21954.covers) CloudFourTree21952.covers) CloudFourTree21705.covers) CloudFourTree22611.covers) CloudFourTree22613.covers) CloudFourTree22627.covers) CloudFourTree14877.covers) CloudFourTree14878.covers) CloudFourTree14894.covers) CloudFourTree36257.covers) CloudFourTree17508.covers) CloudFourTree23252.covers) CloudFourTree36565.covers) CloudFourTree07546.covers) CloudFourTree14669.covers) CloudFourTree14670.covers) CloudFourTree14671.covers) CloudFourTree14672.covers) CloudFourTree14673.covers) CloudFourTree14857.covers) CloudFourTree14858.covers) CloudFourTree14859.covers) CloudFourTree14860.covers) CloudFourTree21696.covers) CloudFourTree36432.covers) CloudFourTree36433.covers) CloudFourTree14905.covers) CloudFourTree26868.covers) CloudFourTree36946.covers) CloudFourTree21936.covers) CloudFourTree14758.covers) CloudFourTree07938.covers) CloudFourTree14168.covers) CloudFourTree07366.covers) CloudFourTree14582.covers) CloudFourTree14584.covers) CloudFourTree14586.covers) CloudFourTree14587.covers) CloudFourTree14588.covers) CloudFourTree14589.covers) CloudFourTree14590.covers) CloudFourTree14591.covers) CloudFourTree14605.covers) CloudFourTree14607.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0061
