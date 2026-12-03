import Dec03.CloudFourRegistrySupport
import Dec03.CloudFourTree10134
import Dec03.CloudFourTree10135
import Dec03.CloudFourTree09551
import Dec03.CloudFourTree09563
import Dec03.CloudFourTree35380
import Dec03.CloudFourTree21896
import Dec03.CloudFourTree11157
import Dec03.CloudFourTree35446
import Dec03.CloudFourTree30795
import Dec03.CloudFourTree21878
import Dec03.CloudFourTree17275
import Dec03.CloudFourTree17276
import Dec03.CloudFourTree08688
import Dec03.CloudFourTree26424
import Dec03.CloudFourTree30823
import Dec03.CloudFourTree29326
import Dec03.CloudFourTree19175
import Dec03.CloudFourTree21346
import Dec03.CloudFourTree27808
import Dec03.CloudFourTree18154
import Dec03.CloudFourTree27835
import Dec03.CloudFourTree29348
import Dec03.CloudFourTree30831
import Dec03.CloudFourTree18170
import Dec03.CloudFourTree35371
import Dec03.CloudFourTree35352
import Dec03.CloudFourTree35353
import Dec03.CloudFourTree22901
import Dec03.CloudFourTree22902
import Dec03.CloudFourTree22903
import Dec03.CloudFourTree22905
import Dec03.CloudFourTree35389
import Dec03.CloudFourTree35390
import Dec03.CloudFourTree20240
import Dec03.CloudFourTree35391
import Dec03.CloudFourTree30861
import Dec03.CloudFourTree17333
import Dec03.CloudFourTree17335
import Dec03.CloudFourTree13281
import Dec03.CloudFourTree13312
import Dec03.CloudFourTree18210
import Dec03.CloudFourTree18211
import Dec03.CloudFourTree18212
import Dec03.CloudFourTree14471
import Dec03.CloudFourTree16520
import Dec03.CloudFourTree26469
import Dec03.CloudFourTree17347
import Dec03.CloudFourTree22720
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourRegistry0054
def cuts : List Cut := CloudFourTree10134.cuts ++ CloudFourTree10135.cuts ++ CloudFourTree09551.cuts ++ CloudFourTree09563.cuts ++ CloudFourTree35380.cuts ++ CloudFourTree21896.cuts ++ CloudFourTree11157.cuts ++ CloudFourTree35446.cuts ++ CloudFourTree30795.cuts ++ CloudFourTree21878.cuts ++ CloudFourTree17275.cuts ++ CloudFourTree17276.cuts ++ CloudFourTree08688.cuts ++ CloudFourTree26424.cuts ++ CloudFourTree30823.cuts ++ CloudFourTree29326.cuts ++ CloudFourTree19175.cuts ++ CloudFourTree21346.cuts ++ CloudFourTree27808.cuts ++ CloudFourTree18154.cuts ++ CloudFourTree27835.cuts ++ CloudFourTree29348.cuts ++ CloudFourTree30831.cuts ++ CloudFourTree18170.cuts ++ CloudFourTree35371.cuts ++ CloudFourTree35352.cuts ++ CloudFourTree35353.cuts ++ CloudFourTree22901.cuts ++ CloudFourTree22902.cuts ++ CloudFourTree22903.cuts ++ CloudFourTree22905.cuts ++ CloudFourTree35389.cuts ++ CloudFourTree35390.cuts ++ CloudFourTree20240.cuts ++ CloudFourTree35391.cuts ++ CloudFourTree30861.cuts ++ CloudFourTree17333.cuts ++ CloudFourTree17335.cuts ++ CloudFourTree13281.cuts ++ CloudFourTree13312.cuts ++ CloudFourTree18210.cuts ++ CloudFourTree18211.cuts ++ CloudFourTree18212.cuts ++ CloudFourTree14471.cuts ++ CloudFourTree16520.cuts ++ CloudFourTree26469.cuts ++ CloudFourTree17347.cuts ++ CloudFourTree22720.cuts
theorem covers : ∀ c ∈ cuts, StrictCut c := CloudFourRegistrySupport.append CloudFourTree10134.covers (CloudFourRegistrySupport.append CloudFourTree10135.covers (CloudFourRegistrySupport.append CloudFourTree09551.covers (CloudFourRegistrySupport.append CloudFourTree09563.covers (CloudFourRegistrySupport.append CloudFourTree35380.covers (CloudFourRegistrySupport.append CloudFourTree21896.covers (CloudFourRegistrySupport.append CloudFourTree11157.covers (CloudFourRegistrySupport.append CloudFourTree35446.covers (CloudFourRegistrySupport.append CloudFourTree30795.covers (CloudFourRegistrySupport.append CloudFourTree21878.covers (CloudFourRegistrySupport.append CloudFourTree17275.covers (CloudFourRegistrySupport.append CloudFourTree17276.covers (CloudFourRegistrySupport.append CloudFourTree08688.covers (CloudFourRegistrySupport.append CloudFourTree26424.covers (CloudFourRegistrySupport.append CloudFourTree30823.covers (CloudFourRegistrySupport.append CloudFourTree29326.covers (CloudFourRegistrySupport.append CloudFourTree19175.covers (CloudFourRegistrySupport.append CloudFourTree21346.covers (CloudFourRegistrySupport.append CloudFourTree27808.covers (CloudFourRegistrySupport.append CloudFourTree18154.covers (CloudFourRegistrySupport.append CloudFourTree27835.covers (CloudFourRegistrySupport.append CloudFourTree29348.covers (CloudFourRegistrySupport.append CloudFourTree30831.covers (CloudFourRegistrySupport.append CloudFourTree18170.covers (CloudFourRegistrySupport.append CloudFourTree35371.covers (CloudFourRegistrySupport.append CloudFourTree35352.covers (CloudFourRegistrySupport.append CloudFourTree35353.covers (CloudFourRegistrySupport.append CloudFourTree22901.covers (CloudFourRegistrySupport.append CloudFourTree22902.covers (CloudFourRegistrySupport.append CloudFourTree22903.covers (CloudFourRegistrySupport.append CloudFourTree22905.covers (CloudFourRegistrySupport.append CloudFourTree35389.covers (CloudFourRegistrySupport.append CloudFourTree35390.covers (CloudFourRegistrySupport.append CloudFourTree20240.covers (CloudFourRegistrySupport.append CloudFourTree35391.covers (CloudFourRegistrySupport.append CloudFourTree30861.covers (CloudFourRegistrySupport.append CloudFourTree17333.covers (CloudFourRegistrySupport.append CloudFourTree17335.covers (CloudFourRegistrySupport.append CloudFourTree13281.covers (CloudFourRegistrySupport.append CloudFourTree13312.covers (CloudFourRegistrySupport.append CloudFourTree18210.covers (CloudFourRegistrySupport.append CloudFourTree18211.covers (CloudFourRegistrySupport.append CloudFourTree18212.covers (CloudFourRegistrySupport.append CloudFourTree14471.covers (CloudFourRegistrySupport.append CloudFourTree16520.covers (CloudFourRegistrySupport.append CloudFourTree26469.covers (CloudFourRegistrySupport.append CloudFourTree17347.covers (CloudFourTree22720.covers)))))))))))))))))))))))))))))))))))))))))))))))
#print axioms covers
end FifthStrict.CloudFourRegistry0054
