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
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree37725.covers) CloudFourTree37726.covers) CloudFourTree37727.covers) CloudFourTree37730.covers) CloudFourTree37731.covers) CloudFourTree37733.covers) CloudFourTree37734.covers) CloudFourTree37736.covers) CloudFourTree23149.covers) CloudFourTree23150.covers) CloudFourTree36109.covers) CloudFourTree36110.covers) CloudFourTree14543.covers) CloudFourTree14545.covers) CloudFourTree14551.covers) CloudFourTree14564.covers) CloudFourTree14565.covers) CloudFourTree14566.covers) CloudFourTree14573.covers) CloudFourTree34426.covers) CloudFourTree13294.covers) CloudFourTree08693.covers) CloudFourTree08695.covers) CloudFourTree08696.covers) CloudFourTree08698.covers) CloudFourTree23245.covers) CloudFourTree23247.covers) CloudFourTree36537.covers) CloudFourTree20261.covers) CloudFourTree30905.covers) CloudFourTree30913.covers) CloudFourTree14316.covers) CloudFourTree14317.covers) CloudFourTree14318.covers) CloudFourTree14319.covers) CloudFourTree14321.covers) CloudFourTree14322.covers) CloudFourTree14323.covers) CloudFourTree14324.covers) CloudFourTree14326.covers) CloudFourTree14327.covers) CloudFourTree14328.covers) CloudFourTree14329.covers) CloudFourTree14330.covers) CloudFourTree14332.covers) CloudFourTree14333.covers) CloudFourTree14334.covers) CloudFourTree14335.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0056
