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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree21453.covers) CloudFourTree18248.covers) CloudFourTree15777.covers) CloudFourTree13378.covers) CloudFourTree06641.covers) CloudFourTree19355.covers) CloudFourTree28061.covers) CloudFourTree21587.covers) CloudFourTree19393.covers) CloudFourTree29628.covers) CloudFourTree10862.covers) CloudFourTree17476.covers) CloudFourTree15274.covers) CloudFourTree20547.covers) CloudFourTree26839.covers) CloudFourTree31449.covers) CloudFourTree18643.covers) CloudFourTree19579.covers) CloudFourTree11469.covers) CloudFourTree16145.covers) CloudFourTree12915.covers) CloudFourTree16196.covers) CloudFourTree11034.covers) CloudFourTree15412.covers) CloudFourTree16916.covers) CloudFourTree09413.covers) CloudFourTree09431.covers) CloudFourTree10537.covers) CloudFourTree15473.covers) CloudFourTree27317.covers) CloudFourTree30218.covers) CloudFourTree19839.covers) CloudFourThreeCore000.covers) CloudFourThreeCore001.covers) CloudFourThreeCore002.covers) CloudFourThreeCore003.covers) CloudFourThreeCore004.covers) CloudFourThreeCore005.covers) CloudFourThreeCore006.covers) CloudFourThreeCore007.covers) CloudFourThreeCore008.covers) CloudFourThreeCore009.covers) CloudFourThreeCore010.covers) CloudFourThreeCore011.covers) CloudFourThreeCore012.covers) CloudFourThreeCore013.covers) CloudFourThreeCore014.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0085
