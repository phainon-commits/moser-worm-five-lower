import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree21453
import Dec03.CloudFourTree18248
import Dec03.CloudFourTree15777
import Dec03.CloudFourTree13378
import Dec03.CloudFourTree06641
import Dec03.CloudFourTree19355
import Dec03.CloudFourTree28061
import Dec03.CloudFourTree21587
import Dec03.CloudFourTree19393
import Dec03.CloudFourTree29628
import Dec03.CloudFourTree10862
import Dec03.CloudFourTree17476
import Dec03.CloudFourTree15274
import Dec03.CloudFourTree20547
import Dec03.CloudFourTree26839
import Dec03.CloudFourTree31449
import Dec03.CloudFourTree18643
import Dec03.CloudFourTree19579
import Dec03.CloudFourTree11469
import Dec03.CloudFourTree16145
import Dec03.CloudFourTree12915
import Dec03.CloudFourTree16196
import Dec03.CloudFourTree11034
import Dec03.CloudFourTree15412
import Dec03.CloudFourTree16916
import Dec03.CloudFourTree09413
import Dec03.CloudFourTree09431
import Dec03.CloudFourTree10537
import Dec03.CloudFourTree15473
import Dec03.CloudFourTree27317
import Dec03.CloudFourTree30218
import Dec03.CloudFourTree19839
import Dec03.CloudFourThreeCore000
import Dec03.CloudFourThreeCore001
import Dec03.CloudFourThreeCore002
import Dec03.CloudFourThreeCore003
import Dec03.CloudFourThreeCore004
import Dec03.CloudFourThreeCore005
import Dec03.CloudFourThreeCore006
import Dec03.CloudFourThreeCore007
import Dec03.CloudFourThreeCore008
import Dec03.CloudFourThreeCore009
import Dec03.CloudFourThreeCore010
import Dec03.CloudFourThreeCore011
import Dec03.CloudFourThreeCore012
import Dec03.CloudFourThreeCore013
import Dec03.CloudFourThreeCore014
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0085
def cuts : List Cut := CloudFourTree21453.cuts ++ CloudFourTree18248.cuts ++ CloudFourTree15777.cuts ++ CloudFourTree13378.cuts ++ CloudFourTree06641.cuts ++ CloudFourTree19355.cuts ++ CloudFourTree28061.cuts ++ CloudFourTree21587.cuts ++ CloudFourTree19393.cuts ++ CloudFourTree29628.cuts ++ CloudFourTree10862.cuts ++ CloudFourTree17476.cuts ++ CloudFourTree15274.cuts ++ CloudFourTree20547.cuts ++ CloudFourTree26839.cuts ++ CloudFourTree31449.cuts ++ CloudFourTree18643.cuts ++ CloudFourTree19579.cuts ++ CloudFourTree11469.cuts ++ CloudFourTree16145.cuts ++ CloudFourTree12915.cuts ++ CloudFourTree16196.cuts ++ CloudFourTree11034.cuts ++ CloudFourTree15412.cuts ++ CloudFourTree16916.cuts ++ CloudFourTree09413.cuts ++ CloudFourTree09431.cuts ++ CloudFourTree10537.cuts ++ CloudFourTree15473.cuts ++ CloudFourTree27317.cuts ++ CloudFourTree30218.cuts ++ CloudFourTree19839.cuts ++ CloudFourThreeCore000.cuts ++ CloudFourThreeCore001.cuts ++ CloudFourThreeCore002.cuts ++ CloudFourThreeCore003.cuts ++ CloudFourThreeCore004.cuts ++ CloudFourThreeCore005.cuts ++ CloudFourThreeCore006.cuts ++ CloudFourThreeCore007.cuts ++ CloudFourThreeCore008.cuts ++ CloudFourThreeCore009.cuts ++ CloudFourThreeCore010.cuts ++ CloudFourThreeCore011.cuts ++ CloudFourThreeCore012.cuts ++ CloudFourThreeCore013.cuts ++ CloudFourThreeCore014.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree21453.covers (CloudFourRegistrySupport.append CloudFourTree18248.covers (CloudFourRegistrySupport.append CloudFourTree15777.covers (CloudFourRegistrySupport.append CloudFourTree13378.covers (CloudFourRegistrySupport.append CloudFourTree06641.covers (CloudFourRegistrySupport.append CloudFourTree19355.covers (CloudFourRegistrySupport.append CloudFourTree28061.covers (CloudFourRegistrySupport.append CloudFourTree21587.covers (CloudFourRegistrySupport.append CloudFourTree19393.covers (CloudFourRegistrySupport.append CloudFourTree29628.covers (CloudFourRegistrySupport.append CloudFourTree10862.covers (CloudFourRegistrySupport.append CloudFourTree17476.covers (CloudFourRegistrySupport.append CloudFourTree15274.covers (CloudFourRegistrySupport.append CloudFourTree20547.covers (CloudFourRegistrySupport.append CloudFourTree26839.covers (CloudFourRegistrySupport.append CloudFourTree31449.covers (CloudFourRegistrySupport.append CloudFourTree18643.covers (CloudFourRegistrySupport.append CloudFourTree19579.covers (CloudFourRegistrySupport.append CloudFourTree11469.covers (CloudFourRegistrySupport.append CloudFourTree16145.covers (CloudFourRegistrySupport.append CloudFourTree12915.covers (CloudFourRegistrySupport.append CloudFourTree16196.covers (CloudFourRegistrySupport.append CloudFourTree11034.covers (CloudFourRegistrySupport.append CloudFourTree15412.covers (CloudFourRegistrySupport.append CloudFourTree16916.covers (CloudFourRegistrySupport.append CloudFourTree09413.covers (CloudFourRegistrySupport.append CloudFourTree09431.covers (CloudFourRegistrySupport.append CloudFourTree10537.covers (CloudFourRegistrySupport.append CloudFourTree15473.covers (CloudFourRegistrySupport.append CloudFourTree27317.covers (CloudFourRegistrySupport.append CloudFourTree30218.covers (CloudFourRegistrySupport.append CloudFourTree19839.covers (CloudFourRegistrySupport.append CloudFourThreeCore000.covers (CloudFourRegistrySupport.append CloudFourThreeCore001.covers (CloudFourRegistrySupport.append CloudFourThreeCore002.covers (CloudFourRegistrySupport.append CloudFourThreeCore003.covers (CloudFourRegistrySupport.append CloudFourThreeCore004.covers (CloudFourRegistrySupport.append CloudFourThreeCore005.covers (CloudFourRegistrySupport.append CloudFourThreeCore006.covers (CloudFourRegistrySupport.append CloudFourThreeCore007.covers (CloudFourRegistrySupport.append CloudFourThreeCore008.covers (CloudFourRegistrySupport.append CloudFourThreeCore009.covers (CloudFourRegistrySupport.append CloudFourThreeCore010.covers (CloudFourRegistrySupport.append CloudFourThreeCore011.covers (CloudFourRegistrySupport.append CloudFourThreeCore012.covers (CloudFourRegistrySupport.append CloudFourThreeCore013.covers (CloudFourThreeCore014.covers))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0085
