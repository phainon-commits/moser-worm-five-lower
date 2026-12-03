import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree03270
import Dec03.CloudFourTree18245
import Dec03.CloudFourTree27912
import Dec03.CloudFourTree26489
import Dec03.CloudFourTree18247
import Dec03.CloudFourTree27918
import Dec03.CloudFourTree21440
import Dec03.CloudFourTree02550
import Dec03.CloudFourTree16494
import Dec03.CloudFourTree17372
import Dec03.CloudFourTree27897
import Dec03.CloudFourTree27950
import Dec03.CloudFourTree21391
import Dec03.CloudFourTree35346
import Dec03.CloudFourTree29446
import Dec03.CloudFourTree27959
import Dec03.CloudFourTree29443
import Dec03.CloudFourTree21457
import Dec03.CloudFourTree15689
import Dec03.CloudFourTree30987
import Dec03.CloudFourTree29465
import Dec03.CloudFourTree21929
import Dec03.CloudFourTree09214
import Dec03.CloudFourTree09572
import Dec03.CloudFourTree35424
import Dec03.CloudFourTree15839
import Dec03.CloudFourTree15841
import Dec03.CloudFourTree18407
import Dec03.CloudFourTree18409
import Dec03.CloudFourTree18410
import Dec03.CloudFourTree32900
import Dec03.CloudFourTree12669
import Dec03.CloudFourTree17435
import Dec03.CloudFourTree17433
import Dec03.CloudFourTree26702
import Dec03.CloudFourTree08667
import Dec03.CloudFourTree08668
import Dec03.CloudFourTree08680
import Dec03.CloudFourTree08682
import Dec03.CloudFourTree21869
import Dec03.CloudFourTree21870
import Dec03.CloudFourTree21868
import Dec03.CloudFourTree22885
import Dec03.CloudFourTree15800
import Dec03.CloudFourTree15809
import Dec03.CloudFourTree21880
import Dec03.CloudFourTree15794
import Dec03.CloudFourTree31101
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0059
def cuts : List Cut := CloudFourTree03270.cuts ++ CloudFourTree18245.cuts ++ CloudFourTree27912.cuts ++ CloudFourTree26489.cuts ++ CloudFourTree18247.cuts ++ CloudFourTree27918.cuts ++ CloudFourTree21440.cuts ++ CloudFourTree02550.cuts ++ CloudFourTree16494.cuts ++ CloudFourTree17372.cuts ++ CloudFourTree27897.cuts ++ CloudFourTree27950.cuts ++ CloudFourTree21391.cuts ++ CloudFourTree35346.cuts ++ CloudFourTree29446.cuts ++ CloudFourTree27959.cuts ++ CloudFourTree29443.cuts ++ CloudFourTree21457.cuts ++ CloudFourTree15689.cuts ++ CloudFourTree30987.cuts ++ CloudFourTree29465.cuts ++ CloudFourTree21929.cuts ++ CloudFourTree09214.cuts ++ CloudFourTree09572.cuts ++ CloudFourTree35424.cuts ++ CloudFourTree15839.cuts ++ CloudFourTree15841.cuts ++ CloudFourTree18407.cuts ++ CloudFourTree18409.cuts ++ CloudFourTree18410.cuts ++ CloudFourTree32900.cuts ++ CloudFourTree12669.cuts ++ CloudFourTree17435.cuts ++ CloudFourTree17433.cuts ++ CloudFourTree26702.cuts ++ CloudFourTree08667.cuts ++ CloudFourTree08668.cuts ++ CloudFourTree08680.cuts ++ CloudFourTree08682.cuts ++ CloudFourTree21869.cuts ++ CloudFourTree21870.cuts ++ CloudFourTree21868.cuts ++ CloudFourTree22885.cuts ++ CloudFourTree15800.cuts ++ CloudFourTree15809.cuts ++ CloudFourTree21880.cuts ++ CloudFourTree15794.cuts ++ CloudFourTree31101.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree03270.covers (CloudFourRegistrySupport.append CloudFourTree18245.covers (CloudFourRegistrySupport.append CloudFourTree27912.covers (CloudFourRegistrySupport.append CloudFourTree26489.covers (CloudFourRegistrySupport.append CloudFourTree18247.covers (CloudFourRegistrySupport.append CloudFourTree27918.covers (CloudFourRegistrySupport.append CloudFourTree21440.covers (CloudFourRegistrySupport.append CloudFourTree02550.covers (CloudFourRegistrySupport.append CloudFourTree16494.covers (CloudFourRegistrySupport.append CloudFourTree17372.covers (CloudFourRegistrySupport.append CloudFourTree27897.covers (CloudFourRegistrySupport.append CloudFourTree27950.covers (CloudFourRegistrySupport.append CloudFourTree21391.covers (CloudFourRegistrySupport.append CloudFourTree35346.covers (CloudFourRegistrySupport.append CloudFourTree29446.covers (CloudFourRegistrySupport.append CloudFourTree27959.covers (CloudFourRegistrySupport.append CloudFourTree29443.covers (CloudFourRegistrySupport.append CloudFourTree21457.covers (CloudFourRegistrySupport.append CloudFourTree15689.covers (CloudFourRegistrySupport.append CloudFourTree30987.covers (CloudFourRegistrySupport.append CloudFourTree29465.covers (CloudFourRegistrySupport.append CloudFourTree21929.covers (CloudFourRegistrySupport.append CloudFourTree09214.covers (CloudFourRegistrySupport.append CloudFourTree09572.covers (CloudFourRegistrySupport.append CloudFourTree35424.covers (CloudFourRegistrySupport.append CloudFourTree15839.covers (CloudFourRegistrySupport.append CloudFourTree15841.covers (CloudFourRegistrySupport.append CloudFourTree18407.covers (CloudFourRegistrySupport.append CloudFourTree18409.covers (CloudFourRegistrySupport.append CloudFourTree18410.covers (CloudFourRegistrySupport.append CloudFourTree32900.covers (CloudFourRegistrySupport.append CloudFourTree12669.covers (CloudFourRegistrySupport.append CloudFourTree17435.covers (CloudFourRegistrySupport.append CloudFourTree17433.covers (CloudFourRegistrySupport.append CloudFourTree26702.covers (CloudFourRegistrySupport.append CloudFourTree08667.covers (CloudFourRegistrySupport.append CloudFourTree08668.covers (CloudFourRegistrySupport.append CloudFourTree08680.covers (CloudFourRegistrySupport.append CloudFourTree08682.covers (CloudFourRegistrySupport.append CloudFourTree21869.covers (CloudFourRegistrySupport.append CloudFourTree21870.covers (CloudFourRegistrySupport.append CloudFourTree21868.covers (CloudFourRegistrySupport.append CloudFourTree22885.covers (CloudFourRegistrySupport.append CloudFourTree15800.covers (CloudFourRegistrySupport.append CloudFourTree15809.covers (CloudFourRegistrySupport.append CloudFourTree21880.covers (CloudFourRegistrySupport.append CloudFourTree15794.covers (CloudFourTree31101.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0059
