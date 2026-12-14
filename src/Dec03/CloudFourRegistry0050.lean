import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree35547
import Dec03.CloudFourTree21937
import Dec03.CloudFourTree21938
import Dec03.CloudFourTree35473
import Dec03.CloudFourTree22957
import Dec03.CloudFourTree34081
import Dec03.CloudFourTree27504
import Dec03.CloudFourTree28925
import Dec03.CloudFourTree35511
import Dec03.CloudFourTree12477
import Dec03.CloudFourTree12484
import Dec03.CloudFourTree15535
import Dec03.CloudFourTree27525
import Dec03.CloudFourTree23260
import Dec03.CloudFourTree35414
import Dec03.CloudFourTree35416
import Dec03.CloudFourTree35565
import Dec03.CloudFourTree16363
import Dec03.CloudFourTree11759
import Dec03.CloudFourTree11761
import Dec03.CloudFourTree21903
import Dec03.CloudFourTree21905
import Dec03.CloudFourTree21906
import Dec03.CloudFourTree21904
import Dec03.CloudFourTree21907
import Dec03.CloudFourTree21908
import Dec03.CloudFourTree16353
import Dec03.CloudFourTree30514
import Dec03.CloudFourTree30515
import Dec03.CloudFourTree30523
import Dec03.CloudFourTree23206
import Dec03.CloudFourTree35460
import Dec03.CloudFourTree35415
import Dec03.CloudFourTree35417
import Dec03.CloudFourTree22910
import Dec03.CloudFourTree32206
import Dec03.CloudFourTree27549
import Dec03.CloudFourTree22138
import Dec03.CloudFourTree35833
import Dec03.CloudFourTree35834
import Dec03.CloudFourTree37089
import Dec03.CloudFourTree29087
import Dec03.CloudFourTree29088
import Dec03.CloudFourTree36756
import Dec03.CloudFourTree32192
import Dec03.CloudFourTree35736
import Dec03.CloudFourTree29092
import Dec03.CloudFourTree35734
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0050
def cuts : List Cut := CloudFourTree35547.cuts ++ CloudFourTree21937.cuts ++ CloudFourTree21938.cuts ++ CloudFourTree35473.cuts ++ CloudFourTree22957.cuts ++ CloudFourTree34081.cuts ++ CloudFourTree27504.cuts ++ CloudFourTree28925.cuts ++ CloudFourTree35511.cuts ++ CloudFourTree12477.cuts ++ CloudFourTree12484.cuts ++ CloudFourTree15535.cuts ++ CloudFourTree27525.cuts ++ CloudFourTree23260.cuts ++ CloudFourTree35414.cuts ++ CloudFourTree35416.cuts ++ CloudFourTree35565.cuts ++ CloudFourTree16363.cuts ++ CloudFourTree11759.cuts ++ CloudFourTree11761.cuts ++ CloudFourTree21903.cuts ++ CloudFourTree21905.cuts ++ CloudFourTree21906.cuts ++ CloudFourTree21904.cuts ++ CloudFourTree21907.cuts ++ CloudFourTree21908.cuts ++ CloudFourTree16353.cuts ++ CloudFourTree30514.cuts ++ CloudFourTree30515.cuts ++ CloudFourTree30523.cuts ++ CloudFourTree23206.cuts ++ CloudFourTree35460.cuts ++ CloudFourTree35415.cuts ++ CloudFourTree35417.cuts ++ CloudFourTree22910.cuts ++ CloudFourTree32206.cuts ++ CloudFourTree27549.cuts ++ CloudFourTree22138.cuts ++ CloudFourTree35833.cuts ++ CloudFourTree35834.cuts ++ CloudFourTree37089.cuts ++ CloudFourTree29087.cuts ++ CloudFourTree29088.cuts ++ CloudFourTree36756.cuts ++ CloudFourTree32192.cuts ++ CloudFourTree35736.cuts ++ CloudFourTree29092.cuts ++ CloudFourTree35734.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourRegistrySupport.append (CloudFourTree35547.covers) CloudFourTree21937.covers) CloudFourTree21938.covers) CloudFourTree35473.covers) CloudFourTree22957.covers) CloudFourTree34081.covers) CloudFourTree27504.covers) CloudFourTree28925.covers) CloudFourTree35511.covers) CloudFourTree12477.covers) CloudFourTree12484.covers) CloudFourTree15535.covers) CloudFourTree27525.covers) CloudFourTree23260.covers) CloudFourTree35414.covers) CloudFourTree35416.covers) CloudFourTree35565.covers) CloudFourTree16363.covers) CloudFourTree11759.covers) CloudFourTree11761.covers) CloudFourTree21903.covers) CloudFourTree21905.covers) CloudFourTree21906.covers) CloudFourTree21904.covers) CloudFourTree21907.covers) CloudFourTree21908.covers) CloudFourTree16353.covers) CloudFourTree30514.covers) CloudFourTree30515.covers) CloudFourTree30523.covers) CloudFourTree23206.covers) CloudFourTree35460.covers) CloudFourTree35415.covers) CloudFourTree35417.covers) CloudFourTree22910.covers) CloudFourTree32206.covers) CloudFourTree27549.covers) CloudFourTree22138.covers) CloudFourTree35833.covers) CloudFourTree35834.covers) CloudFourTree37089.covers) CloudFourTree29087.covers) CloudFourTree29088.covers) CloudFourTree36756.covers) CloudFourTree32192.covers) CloudFourTree35736.covers) CloudFourTree29092.covers) CloudFourTree35734.covers
#print axioms covers
end FifthStrict.CloudFourRegistry0050
