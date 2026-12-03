import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree37229
import Dec03.CloudFourTree37235
import Dec03.CloudFourTree37237
import Dec03.CloudFourTree37265
import Dec03.CloudFourTree37266
import Dec03.CloudFourTree37273
import Dec03.CloudFourTree37275
import Dec03.CloudFourTree37277
import Dec03.CloudFourTree37278
import Dec03.CloudFourTree37328
import Dec03.CloudFourTree37329
import Dec03.CloudFourTree37579
import Dec03.CloudFourTree37601
import Dec03.CloudFourTree37602
import Dec03.CloudFourTree37603
import Dec03.CloudFourTree37604
import Dec03.CloudFourTree37605
import Dec03.CloudFourTree37608
import Dec03.CloudFourTree37609
import Dec03.CloudFourTree37612
import Dec03.CloudFourTree37613
import Dec03.CloudFourTree37614
import Dec03.CloudFourTree37615
import Dec03.CloudFourTree37653
import Dec03.CloudFourTree37655
import Dec03.CloudFourTree37656
import Dec03.CloudFourTree37657
import Dec03.CloudFourTree37666
import Dec03.CloudFourTree37671
import Dec03.CloudFourTree37672
import Dec03.CloudFourTree37729
import Dec03.CloudFourTree37732
import Dec03.CloudFourTree37737
import Dec03.CloudFourTree37738
import Dec03.CloudFourTree37739
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourSupplementRegistry001
def cuts : List Cut := CloudFourTree37229.cuts ++ CloudFourTree37235.cuts ++ CloudFourTree37237.cuts ++ CloudFourTree37265.cuts ++ CloudFourTree37266.cuts ++ CloudFourTree37273.cuts ++ CloudFourTree37275.cuts ++ CloudFourTree37277.cuts ++ CloudFourTree37278.cuts ++ CloudFourTree37328.cuts ++ CloudFourTree37329.cuts ++ CloudFourTree37579.cuts ++ CloudFourTree37601.cuts ++ CloudFourTree37602.cuts ++ CloudFourTree37603.cuts ++ CloudFourTree37604.cuts ++ CloudFourTree37605.cuts ++ CloudFourTree37608.cuts ++ CloudFourTree37609.cuts ++ CloudFourTree37612.cuts ++ CloudFourTree37613.cuts ++ CloudFourTree37614.cuts ++ CloudFourTree37615.cuts ++ CloudFourTree37653.cuts ++ CloudFourTree37655.cuts ++ CloudFourTree37656.cuts ++ CloudFourTree37657.cuts ++ CloudFourTree37666.cuts ++ CloudFourTree37671.cuts ++ CloudFourTree37672.cuts ++ CloudFourTree37729.cuts ++ CloudFourTree37732.cuts ++ CloudFourTree37737.cuts ++ CloudFourTree37738.cuts ++ CloudFourTree37739.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree37229.covers (CloudFourRegistrySupport.append CloudFourTree37235.covers (CloudFourRegistrySupport.append CloudFourTree37237.covers (CloudFourRegistrySupport.append CloudFourTree37265.covers (CloudFourRegistrySupport.append CloudFourTree37266.covers (CloudFourRegistrySupport.append CloudFourTree37273.covers (CloudFourRegistrySupport.append CloudFourTree37275.covers (CloudFourRegistrySupport.append CloudFourTree37277.covers (CloudFourRegistrySupport.append CloudFourTree37278.covers (CloudFourRegistrySupport.append CloudFourTree37328.covers (CloudFourRegistrySupport.append CloudFourTree37329.covers (CloudFourRegistrySupport.append CloudFourTree37579.covers (CloudFourRegistrySupport.append CloudFourTree37601.covers (CloudFourRegistrySupport.append CloudFourTree37602.covers (CloudFourRegistrySupport.append CloudFourTree37603.covers (CloudFourRegistrySupport.append CloudFourTree37604.covers (CloudFourRegistrySupport.append CloudFourTree37605.covers (CloudFourRegistrySupport.append CloudFourTree37608.covers (CloudFourRegistrySupport.append CloudFourTree37609.covers (CloudFourRegistrySupport.append CloudFourTree37612.covers (CloudFourRegistrySupport.append CloudFourTree37613.covers (CloudFourRegistrySupport.append CloudFourTree37614.covers (CloudFourRegistrySupport.append CloudFourTree37615.covers (CloudFourRegistrySupport.append CloudFourTree37653.covers (CloudFourRegistrySupport.append CloudFourTree37655.covers (CloudFourRegistrySupport.append CloudFourTree37656.covers (CloudFourRegistrySupport.append CloudFourTree37657.covers (CloudFourRegistrySupport.append CloudFourTree37666.covers (CloudFourRegistrySupport.append CloudFourTree37671.covers (CloudFourRegistrySupport.append CloudFourTree37672.covers (CloudFourRegistrySupport.append CloudFourTree37729.covers (CloudFourRegistrySupport.append CloudFourTree37732.covers (CloudFourRegistrySupport.append CloudFourTree37737.covers (CloudFourRegistrySupport.append CloudFourTree37738.covers (CloudFourTree37739.covers))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourSupplementRegistry001
