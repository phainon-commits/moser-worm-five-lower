import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree37725
import Dec03.CloudFourTree37726
import Dec03.CloudFourTree37727
import Dec03.CloudFourTree37730
import Dec03.CloudFourTree37731
import Dec03.CloudFourTree37733
import Dec03.CloudFourTree37734
import Dec03.CloudFourTree37736
import Dec03.CloudFourTree23149
import Dec03.CloudFourTree23150
import Dec03.CloudFourTree36109
import Dec03.CloudFourTree36110
import Dec03.CloudFourTree14543
import Dec03.CloudFourTree14545
import Dec03.CloudFourTree14551
import Dec03.CloudFourTree14564
import Dec03.CloudFourTree14565
import Dec03.CloudFourTree14566
import Dec03.CloudFourTree14573
import Dec03.CloudFourTree34426
import Dec03.CloudFourTree13294
import Dec03.CloudFourTree08693
import Dec03.CloudFourTree08695
import Dec03.CloudFourTree08696
import Dec03.CloudFourTree08698
import Dec03.CloudFourTree23245
import Dec03.CloudFourTree23247
import Dec03.CloudFourTree36537
import Dec03.CloudFourTree20261
import Dec03.CloudFourTree30905
import Dec03.CloudFourTree30913
import Dec03.CloudFourTree14316
import Dec03.CloudFourTree14317
import Dec03.CloudFourTree14318
import Dec03.CloudFourTree14319
import Dec03.CloudFourTree14321
import Dec03.CloudFourTree14322
import Dec03.CloudFourTree14323
import Dec03.CloudFourTree14324
import Dec03.CloudFourTree14326
import Dec03.CloudFourTree14327
import Dec03.CloudFourTree14328
import Dec03.CloudFourTree14329
import Dec03.CloudFourTree14330
import Dec03.CloudFourTree14332
import Dec03.CloudFourTree14333
import Dec03.CloudFourTree14334
import Dec03.CloudFourTree14335
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0056
def cuts : List Cut := CloudFourTree37725.cuts ++ CloudFourTree37726.cuts ++ CloudFourTree37727.cuts ++ CloudFourTree37730.cuts ++ CloudFourTree37731.cuts ++ CloudFourTree37733.cuts ++ CloudFourTree37734.cuts ++ CloudFourTree37736.cuts ++ CloudFourTree23149.cuts ++ CloudFourTree23150.cuts ++ CloudFourTree36109.cuts ++ CloudFourTree36110.cuts ++ CloudFourTree14543.cuts ++ CloudFourTree14545.cuts ++ CloudFourTree14551.cuts ++ CloudFourTree14564.cuts ++ CloudFourTree14565.cuts ++ CloudFourTree14566.cuts ++ CloudFourTree14573.cuts ++ CloudFourTree34426.cuts ++ CloudFourTree13294.cuts ++ CloudFourTree08693.cuts ++ CloudFourTree08695.cuts ++ CloudFourTree08696.cuts ++ CloudFourTree08698.cuts ++ CloudFourTree23245.cuts ++ CloudFourTree23247.cuts ++ CloudFourTree36537.cuts ++ CloudFourTree20261.cuts ++ CloudFourTree30905.cuts ++ CloudFourTree30913.cuts ++ CloudFourTree14316.cuts ++ CloudFourTree14317.cuts ++ CloudFourTree14318.cuts ++ CloudFourTree14319.cuts ++ CloudFourTree14321.cuts ++ CloudFourTree14322.cuts ++ CloudFourTree14323.cuts ++ CloudFourTree14324.cuts ++ CloudFourTree14326.cuts ++ CloudFourTree14327.cuts ++ CloudFourTree14328.cuts ++ CloudFourTree14329.cuts ++ CloudFourTree14330.cuts ++ CloudFourTree14332.cuts ++ CloudFourTree14333.cuts ++ CloudFourTree14334.cuts ++ CloudFourTree14335.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree37725.covers (CloudFourRegistrySupport.append CloudFourTree37726.covers (CloudFourRegistrySupport.append CloudFourTree37727.covers (CloudFourRegistrySupport.append CloudFourTree37730.covers (CloudFourRegistrySupport.append CloudFourTree37731.covers (CloudFourRegistrySupport.append CloudFourTree37733.covers (CloudFourRegistrySupport.append CloudFourTree37734.covers (CloudFourRegistrySupport.append CloudFourTree37736.covers (CloudFourRegistrySupport.append CloudFourTree23149.covers (CloudFourRegistrySupport.append CloudFourTree23150.covers (CloudFourRegistrySupport.append CloudFourTree36109.covers (CloudFourRegistrySupport.append CloudFourTree36110.covers (CloudFourRegistrySupport.append CloudFourTree14543.covers (CloudFourRegistrySupport.append CloudFourTree14545.covers (CloudFourRegistrySupport.append CloudFourTree14551.covers (CloudFourRegistrySupport.append CloudFourTree14564.covers (CloudFourRegistrySupport.append CloudFourTree14565.covers (CloudFourRegistrySupport.append CloudFourTree14566.covers (CloudFourRegistrySupport.append CloudFourTree14573.covers (CloudFourRegistrySupport.append CloudFourTree34426.covers (CloudFourRegistrySupport.append CloudFourTree13294.covers (CloudFourRegistrySupport.append CloudFourTree08693.covers (CloudFourRegistrySupport.append CloudFourTree08695.covers (CloudFourRegistrySupport.append CloudFourTree08696.covers (CloudFourRegistrySupport.append CloudFourTree08698.covers (CloudFourRegistrySupport.append CloudFourTree23245.covers (CloudFourRegistrySupport.append CloudFourTree23247.covers (CloudFourRegistrySupport.append CloudFourTree36537.covers (CloudFourRegistrySupport.append CloudFourTree20261.covers (CloudFourRegistrySupport.append CloudFourTree30905.covers (CloudFourRegistrySupport.append CloudFourTree30913.covers (CloudFourRegistrySupport.append CloudFourTree14316.covers (CloudFourRegistrySupport.append CloudFourTree14317.covers (CloudFourRegistrySupport.append CloudFourTree14318.covers (CloudFourRegistrySupport.append CloudFourTree14319.covers (CloudFourRegistrySupport.append CloudFourTree14321.covers (CloudFourRegistrySupport.append CloudFourTree14322.covers (CloudFourRegistrySupport.append CloudFourTree14323.covers (CloudFourRegistrySupport.append CloudFourTree14324.covers (CloudFourRegistrySupport.append CloudFourTree14326.covers (CloudFourRegistrySupport.append CloudFourTree14327.covers (CloudFourRegistrySupport.append CloudFourTree14328.covers (CloudFourRegistrySupport.append CloudFourTree14329.covers (CloudFourRegistrySupport.append CloudFourTree14330.covers (CloudFourRegistrySupport.append CloudFourTree14332.covers (CloudFourRegistrySupport.append CloudFourTree14333.covers (CloudFourRegistrySupport.append CloudFourTree14334.covers (CloudFourTree14335.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0056
