import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree21884
import Dec03.CloudFourTree21885
import Dec03.CloudFourTree15202
import Dec03.CloudFourTree15203
import Dec03.CloudFourTree15204
import Dec03.CloudFourTree15205
import Dec03.CloudFourTree15206
import Dec03.CloudFourTree15207
import Dec03.CloudFourTree15208
import Dec03.CloudFourTree15209
import Dec03.CloudFourTree15210
import Dec03.CloudFourTree15211
import Dec03.CloudFourTree15212
import Dec03.CloudFourTree15213
import Dec03.CloudFourTree15214
import Dec03.CloudFourTree15215
import Dec03.CloudFourTree15216
import Dec03.CloudFourTree21934
import Dec03.CloudFourTree21888
import Dec03.CloudFourTree17940
import Dec03.CloudFourTree11089
import Dec03.CloudFourTree11093
import Dec03.CloudFourTree18902
import Dec03.CloudFourTree28914
import Dec03.CloudFourTree19946
import Dec03.CloudFourTree15536
import Dec03.CloudFourTree27509
import Dec03.CloudFourTree15515
import Dec03.CloudFourTree20008
import Dec03.CloudFourTree20009
import Dec03.CloudFourTree16428
import Dec03.CloudFourTree16429
import Dec03.CloudFourTree18081
import Dec03.CloudFourTree12499
import Dec03.CloudFourTree17036
import Dec03.CloudFourTree27657
import Dec03.CloudFourTree17187
import Dec03.CloudFourTree19068
import Dec03.CloudFourTree26352
import Dec03.CloudFourTree30653
import Dec03.CloudFourTree16414
import Dec03.CloudFourTree06584
import Dec03.CloudFourTree30848
import Dec03.CloudFourTree18217
import Dec03.CloudFourTree11830
import Dec03.CloudFourTree08694
import Dec03.CloudFourTree09644
import Dec03.CloudFourTree11959
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0084
def cuts : List Cut := CloudFourTree21884.cuts ++ CloudFourTree21885.cuts ++ CloudFourTree15202.cuts ++ CloudFourTree15203.cuts ++ CloudFourTree15204.cuts ++ CloudFourTree15205.cuts ++ CloudFourTree15206.cuts ++ CloudFourTree15207.cuts ++ CloudFourTree15208.cuts ++ CloudFourTree15209.cuts ++ CloudFourTree15210.cuts ++ CloudFourTree15211.cuts ++ CloudFourTree15212.cuts ++ CloudFourTree15213.cuts ++ CloudFourTree15214.cuts ++ CloudFourTree15215.cuts ++ CloudFourTree15216.cuts ++ CloudFourTree21934.cuts ++ CloudFourTree21888.cuts ++ CloudFourTree17940.cuts ++ CloudFourTree11089.cuts ++ CloudFourTree11093.cuts ++ CloudFourTree18902.cuts ++ CloudFourTree28914.cuts ++ CloudFourTree19946.cuts ++ CloudFourTree15536.cuts ++ CloudFourTree27509.cuts ++ CloudFourTree15515.cuts ++ CloudFourTree20008.cuts ++ CloudFourTree20009.cuts ++ CloudFourTree16428.cuts ++ CloudFourTree16429.cuts ++ CloudFourTree18081.cuts ++ CloudFourTree12499.cuts ++ CloudFourTree17036.cuts ++ CloudFourTree27657.cuts ++ CloudFourTree17187.cuts ++ CloudFourTree19068.cuts ++ CloudFourTree26352.cuts ++ CloudFourTree30653.cuts ++ CloudFourTree16414.cuts ++ CloudFourTree06584.cuts ++ CloudFourTree30848.cuts ++ CloudFourTree18217.cuts ++ CloudFourTree11830.cuts ++ CloudFourTree08694.cuts ++ CloudFourTree09644.cuts ++ CloudFourTree11959.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree21884.covers) CloudFourTree21885.covers) CloudFourTree15202.covers) CloudFourTree15203.covers) CloudFourTree15204.covers) CloudFourTree15205.covers) CloudFourTree15206.covers) CloudFourTree15207.covers) CloudFourTree15208.covers) CloudFourTree15209.covers) CloudFourTree15210.covers) CloudFourTree15211.covers) CloudFourTree15212.covers) CloudFourTree15213.covers) CloudFourTree15214.covers) CloudFourTree15215.covers) CloudFourTree15216.covers) CloudFourTree21934.covers) CloudFourTree21888.covers) CloudFourTree17940.covers) CloudFourTree11089.covers) CloudFourTree11093.covers) CloudFourTree18902.covers) CloudFourTree28914.covers) CloudFourTree19946.covers) CloudFourTree15536.covers) CloudFourTree27509.covers) CloudFourTree15515.covers) CloudFourTree20008.covers) CloudFourTree20009.covers) CloudFourTree16428.covers) CloudFourTree16429.covers) CloudFourTree18081.covers) CloudFourTree12499.covers) CloudFourTree17036.covers) CloudFourTree27657.covers) CloudFourTree17187.covers) CloudFourTree19068.covers) CloudFourTree26352.covers) CloudFourTree30653.covers) CloudFourTree16414.covers) CloudFourTree06584.covers) CloudFourTree30848.covers) CloudFourTree18217.covers) CloudFourTree11830.covers) CloudFourTree08694.covers) CloudFourTree09644.covers) CloudFourTree11959.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0084
