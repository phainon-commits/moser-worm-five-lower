import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree28661
import Dec03.CloudFourTree30146
import Dec03.CloudFourTree28662
import Dec03.CloudFourTree28694
import Dec03.CloudFourTree30152
import Dec03.CloudFourTree28726
import Dec03.CloudFourTree33698
import Dec03.CloudFourTree30167
import Dec03.CloudFourTree27318
import Dec03.CloudFourTree25987
import Dec03.CloudFourTree18826
import Dec03.CloudFourTree30150
import Dec03.CloudFourTree31825
import Dec03.CloudFourTree11728
import Dec03.CloudFourTree02863
import Dec03.CloudFourTree16939
import Dec03.CloudFourTree10548
import Dec03.CloudFourTree05843
import Dec03.CloudFourTree30213
import Dec03.CloudFourTree16316
import Dec03.CloudFourTree16318
import Dec03.CloudFourTree27283
import Dec03.CloudFourTree20860
import Dec03.CloudFourTree16917
import Dec03.CloudFourTree04596
import Dec03.CloudFourTree33731
import Dec03.CloudFourTree30311
import Dec03.CloudFourTree36990
import Dec03.CloudFourTree15470
import Dec03.CloudFourTree31961
import Dec03.CloudFourTree06606
import Dec03.CloudFourTree02904
import Dec03.CloudFourTree11134
import Dec03.CloudFourTree32029
import Dec03.CloudFourTree32043
import Dec03.CloudFourTree28902
import Dec03.CloudFourTree32055
import Dec03.CloudFourTree28903
import Dec03.CloudFourTree32054
import Dec03.CloudFourTree30382
import Dec03.CloudFourTree30383
import Dec03.CloudFourTree28901
import Dec03.CloudFourTree19880
import Dec03.CloudFourTree19884
import Dec03.CloudFourTree19885
import Dec03.CloudFourTree32083
import Dec03.CloudFourTree18874
import Dec03.CloudFourTree18882
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0068
def cuts : List Cut := CloudFourTree28661.cuts ++ CloudFourTree30146.cuts ++ CloudFourTree28662.cuts ++ CloudFourTree28694.cuts ++ CloudFourTree30152.cuts ++ CloudFourTree28726.cuts ++ CloudFourTree33698.cuts ++ CloudFourTree30167.cuts ++ CloudFourTree27318.cuts ++ CloudFourTree25987.cuts ++ CloudFourTree18826.cuts ++ CloudFourTree30150.cuts ++ CloudFourTree31825.cuts ++ CloudFourTree11728.cuts ++ CloudFourTree02863.cuts ++ CloudFourTree16939.cuts ++ CloudFourTree10548.cuts ++ CloudFourTree05843.cuts ++ CloudFourTree30213.cuts ++ CloudFourTree16316.cuts ++ CloudFourTree16318.cuts ++ CloudFourTree27283.cuts ++ CloudFourTree20860.cuts ++ CloudFourTree16917.cuts ++ CloudFourTree04596.cuts ++ CloudFourTree33731.cuts ++ CloudFourTree30311.cuts ++ CloudFourTree36990.cuts ++ CloudFourTree15470.cuts ++ CloudFourTree31961.cuts ++ CloudFourTree06606.cuts ++ CloudFourTree02904.cuts ++ CloudFourTree11134.cuts ++ CloudFourTree32029.cuts ++ CloudFourTree32043.cuts ++ CloudFourTree28902.cuts ++ CloudFourTree32055.cuts ++ CloudFourTree28903.cuts ++ CloudFourTree32054.cuts ++ CloudFourTree30382.cuts ++ CloudFourTree30383.cuts ++ CloudFourTree28901.cuts ++ CloudFourTree19880.cuts ++ CloudFourTree19884.cuts ++ CloudFourTree19885.cuts ++ CloudFourTree32083.cuts ++ CloudFourTree18874.cuts ++ CloudFourTree18882.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree28661.covers) CloudFourTree30146.covers) CloudFourTree28662.covers) CloudFourTree28694.covers) CloudFourTree30152.covers) CloudFourTree28726.covers) CloudFourTree33698.covers) CloudFourTree30167.covers) CloudFourTree27318.covers) CloudFourTree25987.covers) CloudFourTree18826.covers) CloudFourTree30150.covers) CloudFourTree31825.covers) CloudFourTree11728.covers) CloudFourTree02863.covers) CloudFourTree16939.covers) CloudFourTree10548.covers) CloudFourTree05843.covers) CloudFourTree30213.covers) CloudFourTree16316.covers) CloudFourTree16318.covers) CloudFourTree27283.covers) CloudFourTree20860.covers) CloudFourTree16917.covers) CloudFourTree04596.covers) CloudFourTree33731.covers) CloudFourTree30311.covers) CloudFourTree36990.covers) CloudFourTree15470.covers) CloudFourTree31961.covers) CloudFourTree06606.covers) CloudFourTree02904.covers) CloudFourTree11134.covers) CloudFourTree32029.covers) CloudFourTree32043.covers) CloudFourTree28902.covers) CloudFourTree32055.covers) CloudFourTree28903.covers) CloudFourTree32054.covers) CloudFourTree30382.covers) CloudFourTree30383.covers) CloudFourTree28901.covers) CloudFourTree19880.covers) CloudFourTree19884.covers) CloudFourTree19885.covers) CloudFourTree32083.covers) CloudFourTree18874.covers) CloudFourTree18882.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0068
