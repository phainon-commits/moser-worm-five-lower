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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree28661.covers (CloudFourRegistrySupport.append CloudFourTree30146.covers (CloudFourRegistrySupport.append CloudFourTree28662.covers (CloudFourRegistrySupport.append CloudFourTree28694.covers (CloudFourRegistrySupport.append CloudFourTree30152.covers (CloudFourRegistrySupport.append CloudFourTree28726.covers (CloudFourRegistrySupport.append CloudFourTree33698.covers (CloudFourRegistrySupport.append CloudFourTree30167.covers (CloudFourRegistrySupport.append CloudFourTree27318.covers (CloudFourRegistrySupport.append CloudFourTree25987.covers (CloudFourRegistrySupport.append CloudFourTree18826.covers (CloudFourRegistrySupport.append CloudFourTree30150.covers (CloudFourRegistrySupport.append CloudFourTree31825.covers (CloudFourRegistrySupport.append CloudFourTree11728.covers (CloudFourRegistrySupport.append CloudFourTree02863.covers (CloudFourRegistrySupport.append CloudFourTree16939.covers (CloudFourRegistrySupport.append CloudFourTree10548.covers (CloudFourRegistrySupport.append CloudFourTree05843.covers (CloudFourRegistrySupport.append CloudFourTree30213.covers (CloudFourRegistrySupport.append CloudFourTree16316.covers (CloudFourRegistrySupport.append CloudFourTree16318.covers (CloudFourRegistrySupport.append CloudFourTree27283.covers (CloudFourRegistrySupport.append CloudFourTree20860.covers (CloudFourRegistrySupport.append CloudFourTree16917.covers (CloudFourRegistrySupport.append CloudFourTree04596.covers (CloudFourRegistrySupport.append CloudFourTree33731.covers (CloudFourRegistrySupport.append CloudFourTree30311.covers (CloudFourRegistrySupport.append CloudFourTree36990.covers (CloudFourRegistrySupport.append CloudFourTree15470.covers (CloudFourRegistrySupport.append CloudFourTree31961.covers (CloudFourRegistrySupport.append CloudFourTree06606.covers (CloudFourRegistrySupport.append CloudFourTree02904.covers (CloudFourRegistrySupport.append CloudFourTree11134.covers (CloudFourRegistrySupport.append CloudFourTree32029.covers (CloudFourRegistrySupport.append CloudFourTree32043.covers (CloudFourRegistrySupport.append CloudFourTree28902.covers (CloudFourRegistrySupport.append CloudFourTree32055.covers (CloudFourRegistrySupport.append CloudFourTree28903.covers (CloudFourRegistrySupport.append CloudFourTree32054.covers (CloudFourRegistrySupport.append CloudFourTree30382.covers (CloudFourRegistrySupport.append CloudFourTree30383.covers (CloudFourRegistrySupport.append CloudFourTree28901.covers (CloudFourRegistrySupport.append CloudFourTree19880.covers (CloudFourRegistrySupport.append CloudFourTree19884.covers (CloudFourRegistrySupport.append CloudFourTree19885.covers (CloudFourRegistrySupport.append CloudFourTree32083.covers (CloudFourRegistrySupport.append CloudFourTree18874.covers (CloudFourTree18882.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0068
